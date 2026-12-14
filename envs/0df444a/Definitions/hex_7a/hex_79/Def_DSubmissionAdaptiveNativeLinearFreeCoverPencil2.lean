-- Prove2me | Definitions.hex_7a.hex_79.Def_DSubmissionAdaptiveNativeLinearFreeCoverPencil2
-- name    : DSubmissionAdaptiveNativeLinearFreeCoverPencil2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:08:50.902318+00:00
-- url     : https://prove2.me/theorems/7a79fd1b-db6b-5e71-8f21-355a14edd032
-- title:
--   D module Submission.AdaptiveNative.LinearFreeCoverPencil
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_7f.hex_34.Def_DSubmissionAdaptiveNativeFreePlanBankRAM
import Definitions.hex_0e.hex_25.Def_DSubmissionAdaptiveNativeChargedPlanBankRAM2
import Definitions.hex_88.hex_a9.Def_DSubmissionAdaptiveNativeLinearChargedPencil
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # First-hit coefficients of the numerical free-rectangle family -/
namespace AdaptiveDFT.LinearFreeCoverPencil
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveLinearCover (Bits Tuple cosetLabel cosetColour firstHit separates)
open AdaptiveLinearCondition (Difference hitTuples)
open LinearFreeProjectionGeometry (Round localLabel code members)
open LinearCoverLiveSpectrumRAM (active)
open LinearCosetDifferenceRAM (livePivots livePivots_least)
open LinearFreeDescriptorsRAM (live)
open LinearChargedMembersRAM (weave project fixedCount selected)
open ChargedFrameWordsRAM (digit)
open LinearChargedPencil (agreements)
noncomputable section
open scoped Classical
variable {s k : ℕ}

/-- Coordinates of one actual sparse query contribution, before packing
colour and both endpoint rows with the canonical Walsh pack equivalence. -/
abbrev LocalIndex (s k : ℕ) := Fin (live s k) × Bits (Fin s) × Bits (Fin (s*k)) × Bits (Fin (s*k))
def roundIndex (i : Fin (live s k)) : Round s k := ⟨i.val,i.isLt.trans_le (LinearFreeDescriptorsRAM.live_le ..)⟩
theorem active_round (i : Fin (live s k)) : (active (roundIndex i)).Nonempty :=
  (LinearFreeDescriptorsRAM.lt_live_iff _).mp i.isLt

def pairAt (i : LocalIndex s k) : Tuple s (k+1) × Tuple s (k+1) :=
  (localLabel (roundIndex i.1) (active_round i.1) i.2.1 i.2.2.1 false,
   localLabel (roundIndex i.1) (active_round i.1) i.2.1 i.2.2.2 true)
def hitAt (i : LocalIndex s k) := (pairAt i).1+(pairAt i).2 ∈ hitTuples s (k+1) (roundIndex i.1)

def wordEquiv (j : Fin (live s k)) (c : Bits (Fin s)) (u : Bits (Fin (s*k))) :=
  let p := livePivots (active (roundIndex j)) (active_round j)
  cosetLabel (AdaptiveLinearCondition.forms (active (roundIndex j))) p c (LinearCosetDifferenceOrder.coordinates p u)
theorem joint_inj (j : Fin (live s k)) {c d : Bits (Fin s)} {u v : Bits (Fin (s*k))}
    (h : wordEquiv j c u=wordEquiv j d v) : c=d ∧ u=v := by
  let a := AdaptiveLinearCondition.forms (active (roundIndex j))
  let p := livePivots (active (roundIndex j)) (active_round j)
  have hp := (livePivots_least (active (roundIndex j)) (active_round j)).1
  let e := AdaptiveLinearCover.cosetEquiv a p hp
  have he : (c,LinearCosetDifferenceOrder.coordinates p u)=(d,LinearCosetDifferenceOrder.coordinates p v) := e.injective h
  refine ⟨congrArg Prod.fst he,?_⟩
  have h' := congrArg Prod.snd he
  funext l
  simpa only [LinearCosetDifferenceOrder.coordinates,Function.comp_apply,Equiv.symm_apply_apply] using
    congrFun h' (LinearCosetDifferenceOrder.order p l)

theorem reconstruct (j : Fin (live s k)) (x : Tuple s (k+1)) :
    ∃ u,wordEquiv j (cosetColour (AdaptiveLinearCondition.family s (k+1) (roundIndex j)) x) u=x := by
  let a := AdaptiveLinearCondition.forms (active (roundIndex j))
  let p := livePivots (active (roundIndex j)) (active_round j)
  let r := AdaptiveLinearCover.project p x
  let v := r ∘ (LinearCosetDifferenceOrder.order p)
  have he : LinearCosetDifferenceOrder.coordinates p v=r := by funext t; simp [LinearCosetDifferenceOrder.coordinates,v]
  exact ⟨v,by change cosetLabel a p (cosetColour a x) (LinearCosetDifferenceOrder.coordinates p v)=_
              rw [he]; exact AdaptiveLinearCover.label_reconstruct _ _ (livePivots_least _ _).1 _⟩

theorem opposite_colour (a x y : Tuple s (k+1)) (h : separates a (x+y)) :
    cosetColour a y=cosetColour a x+1 := by
  funext l
  have hl := h l
  change AdaptiveLinearCover.dot (a l) (x l+y l)=1 at hl
  have he : AdaptiveLinearCover.dot (a l) (x l+y l) = AdaptiveLinearCover.dot (a l) (x l)+AdaptiveLinearCover.dot (a l) (y l) := by simp [AdaptiveLinearCover.dot,mul_add,sum_add_distrib]
  rw [he] at hl
  change AdaptiveLinearCover.dot (a l) (y l)=AdaptiveLinearCover.dot (a l) (x l)+1
  rw [←hl,←add_assoc,CharTwo.add_self_eq_zero,zero_add]

/-- A tuple of unequal letters is assigned to exactly one live numeric
round, one source colour and one pair of packed endpoint row coordinates. -/
theorem local_unique (x y : Tuple s (k+1)) (hne : ∀ l,x l≠y l) :
    ∃! i : LocalIndex s k,pairAt i=(x,y) ∧ hitAt i := by
  classical
  have hn (l : Fin s) : (x+y) l≠0 := by
    intro h
    apply hne l
    funext z
    have hh := congrFun h z
    change x l z+y l z=0 at hh
    have hr := congrArg (·+y l z) hh
    simpa only [add_assoc,CharTwo.add_self_eq_zero,add_zero,zero_add] using hr
  let z : Difference s (k+1) := fun l => ⟨(x+y) l,hn l⟩
  obtain ⟨J,hJ,unique⟩ := AdaptiveLinearCondition.family_firstHit z
  have hit := (AdaptiveLinearCondition.hit_iff_first J z).mpr hJ
  have hz : z∈active J := (mem_filter.mp hit).1
  let j : Fin (live s k) := ⟨J.val,(LinearFreeDescriptorsRAM.lt_live_iff J).mpr ⟨z,hz⟩⟩
  let c := cosetColour (AdaptiveLinearCondition.family s (k+1) J) x
  obtain ⟨u,hu⟩ := reconstruct j x
  obtain ⟨v,hv⟩ := reconstruct j y
  rw [opposite_colour (AdaptiveLinearCondition.family s (k+1) (roundIndex j)) x y hJ.1] at hv
  change wordEquiv j c u=x at hu
  change wordEquiv j (c+1) v=y at hv
  let t : LocalIndex s k := (j,c,u,v)
  have hp : pairAt t=(x,y) := Prod.ext hu hv
  have hf : hitAt t := by change (pairAt t).1+(pairAt t).2∈_; rw [hp]; exact (AdaptiveLinearCondition.hitTuples_iff _ _).mpr hJ
  refine ⟨t,⟨hp,hf⟩,?_⟩
  rintro ⟨j',c',u',v'⟩ ⟨hpair,hh⟩
  have hfirst := (AdaptiveLinearCondition.hitTuples_iff _ _).mp hh
  rw [hpair] at hfirst
  have : j'=j := Fin.ext (congrArg (fun h : Round s k => h.val) (unique (roundIndex j') hfirst))
  subst j'
  have hx : wordEquiv j c' u'=x := congrArg Prod.fst hpair
  have hy : wordEquiv j (c'+1) v'=y := congrArg Prod.snd hpair
  obtain ⟨hc,he⟩ := joint_inj j (hx.trans hu.symm)
  subst c'; subst u'
  have htail := (joint_inj j (hy.trans hv.symm)).2
  subst v'; rfl

theorem pair_different (i : LocalIndex s k) (l : Fin s) : (pairAt i).1 l≠(pairAt i).2 l :=
  AdaptiveLinearCover.opposite_ne _ _ (livePivots_least _ _).1 _ _ _ l

def payload (n : ℕ) (u : Bits (Fin n)) : Tape ℂ := by
  classical exact Tape.tab (2^n) fun i => if i=FlatLabelConvolutionRAM.pack n u then 1 else 0

/-- A physical one-lane impulse extracts exactly the first-hit tap at the
two packed endpoints, using the spectrum stored in the returned round tape. -/
theorem spectrum_entry (i : LocalIndex s k) :
    let X := payload (s*k) i.2.2.1
    let spec := (LinearCoverLiveSpectrumRAM.spectra s k).look i.1.val (Tape.empty _)
    (run (FlatLabelConvolutionRAM.mix .left) ((s*k,1),spec,X)).val.look (FlatLabelConvolutionRAM.pack _ i.2.2.2) 0 =
      if hitAt i then (1:ℂ) else 0 := by
  classical
  intro X spec
  let j := roundIndex i.1
  have hs : spec=(run LinearCoverLiveSpectrumRAM.prepare ((s,k),j.val,LinearCoverLiveSpectrumRAM.colours s k)).val := by
    rw [(LinearCoverLiveSpectrumRAM.prepare_ok j (active_round i.1)).result]
    change (LinearCoverLiveSpectrumRAM.spectra s k).look j.val (Tape.empty _)=_
    rw [Tape.look_of_lt _ _ j.isLt]; simp [LinearCoverLiveSpectrumRAM.spectra,show (active j).Nonempty from active_round i.1]
  have ht := LinearCoverLiveSpectrumRAM.mix_chart j (active_round i.1) i.2.1 .left 1 X (by simp [X,payload]) 0 (by decide) i.2.2.2
  simp only [mul_one,add_zero] at ht
  rw [hs,ht,Finset.sum_eq_single i.2.2.1]
  · simp only [X,payload,Tape.look_tab,if_pos (FlatLabelConvolutionRAM.pack_lt _ _),ite_true,mul_one]
    split_ifs <;> first | rfl | contradiction
  · intro u _ hu
    have h' : FlatLabelConvolutionRAM.pack _ u≠FlatLabelConvolutionRAM.pack _ i.2.2.1 :=
      fun eq => hu ((FlatLabelConvolutionRAM.packEquiv _).injective (Fin.ext eq))
    simp [X,payload,Tape.look_tab,FlatLabelConvolutionRAM.pack_lt,h']
  · simp

def tupleWord {s b : ℕ} (x : Tuple s b) := LinearFreeCosetWordsRAM.join (2^b) (⟨s,fun l => code (x l)⟩ : Tape ℕ) s
theorem tuple_read {b : ℕ} (x : Tuple s b) (l : Fin s) : digit (2^b) s (tupleWord x) l=code (x l) := by
  let T : Tape ℕ := ⟨s,fun j => code (x j)⟩
  have hb (j : ℕ) (hj : j<s) : T.look j 0<2^b := by rw [Tape.look_of_lt _ _ hj]; exact LinearFreeProjectionGeometry.code_bound _
  exact (LinearFreeProjectionGeometry.join_digit _ T s l (Nat.two_pow_pos _) l.isLt hb).trans (Tape.look_of_lt _ _ l.isLt)
theorem tuple_bound {b : ℕ} (x : Tuple s b) : tupleWord x<(2^b)^s := by
  let T : Tape ℕ := ⟨s,fun l => code (x l)⟩
  apply LinearFreeCosetWordsRAM.join_lt (2^b) T s (Nat.two_pow_pos _) le_rfl
  intro l hl; rw [Tape.look_of_lt T 0 hl]; exact LinearFreeProjectionGeometry.code_bound _
def tupleEquiv (s b : ℕ) : Tuple s b ≃ Fin ((2^b)^s) :=
  Equiv.ofBijective (fun x => ⟨tupleWord x,tuple_bound x⟩) ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
    intro x y h; funext i; apply LinearFreeProjectionGeometry.code_injective
    rw [←tuple_read x i,←tuple_read y i]; exact congrArg (fun z : Fin ((2^b)^s) => digit (2^b) s z.val i) h,
    by simp [Tuple,AdaptiveLinearCover.Letter,Bits,ZMod.card]⟩)

def ambient (L mask fixed : ℕ) (i : LocalIndex s k) : ℕ×ℕ :=
  (weave (2^(k+1)) mask L (tupleWord (pairAt i).1) fixed, weave (2^(k+1)) mask L (tupleWord (pairAt i).2) fixed)

theorem emitted_pair (L mask fixed : ℕ) (i : LocalIndex s k) :
    let E := fun dst => members (roundIndex i.1) (active_round i.1) L mask fixed i.2.1 dst
    (((E false).look (FlatLabelConvolutionRAM.pack _ i.2.2.1) (0,Tape.empty _)).1,
      ((E true).look (FlatLabelConvolutionRAM.pack _ i.2.2.2) (0,Tape.empty _)).1)=ambient L mask fixed i := by
  intro E
  apply Prod.ext
  · exact congrArg (fun w : ℕ×Tape ℕ => w.1) (LinearFreeMembersRAM.read_member (roundIndex i.1) (active_round i.1) L mask fixed i.2.1 i.2.2.1 false)
  · exact congrArg (fun w : ℕ×Tape ℕ => w.1) (LinearFreeMembersRAM.read_member (roundIndex i.1) (active_round i.1) L mask fixed i.2.1 i.2.2.2 true)

theorem digit_tail {i n : ℕ} (q x : ℕ) (hi : i<n) : digit q (n+1) x i=digit q n (x/q) i := by
  dsimp only [digit]; rw [Nat.div_div_eq_div_mul,show n+1-1-i=(n-1-i)+1 by omega,pow_succ']
theorem agreements_read (q L x y i : ℕ) (hi : i<L) :
    i∈agreements q L x y ↔ digit q L x i=digit q L y i := by
  induction L generalizing x y with
  | zero => omega
  | succ n ih =>
    rw [agreements]; by_cases h : i=n
    · subst i
      have hn : n∉agreements q n (x/q) (y/q) := fun hm => (Nat.lt_irrefl _) (mem_range.mp (LinearChargedPencil.matches_subset _ _ _ _ hm))
      by_cases hxy : x%q=y%q <;> simp [hxy,digit,hn]
    · have hi' : i<n := by omega
      rw [digit_tail q x hi',digit_tail q y hi']
      by_cases hxy : x%q=y%q <;> simp [hxy,h,ih _ _ hi']

def differences (q L x y : ℕ) := range L \ agreements q L x y
theorem support_size (D : Finset ℕ) {L : ℕ} (hd : D⊆range L) : fixedCount (SparseMiddleGradesRAM.encode D) L=D.card := by
  rw [LinearChargedDescriptorsRAM.fixedCount_encode,inter_eq_left.mpr hd]

theorem different_support (L mask fixed : ℕ) (i : LocalIndex s k) (hm : fixedCount mask L=s)
    (z : Fin L) :
    digit (2^(k+1)) L (ambient L mask fixed i).1 z ≠ digit (2^(k+1)) L (ambient L mask fixed i).2 z ↔ selected mask z≠0 := by
  change digit _ _ (weave _ _ _ _ _) _≠digit _ _ (weave _ _ _ _ _) _ ↔ _
  rw [LinearFreeProjectionGeometry.weave_digit _ _ _ _ _ _ (Nat.two_pow_pos _) z.isLt,
    LinearFreeProjectionGeometry.weave_digit _ _ _ _ _ _ (Nat.two_pow_pos _) z.isLt]
  by_cases hz : selected mask z=0
  · simp [hz]
  · have idx : fixedCount mask z<s := by
      have mono (r n : ℕ) (h : r≤n) : fixedCount mask r≤fixedCount mask n := by
        induction h with
        | refl => rfl
        | step h ih => rw [fixedCount]; split <;> omega
      have hl := mono (z+1) L z.isLt
      simpa [fixedCount,hz,hm] using hl
    let r : Fin s := ⟨fixedCount mask z,idx⟩
    have h₁ := tuple_read (pairAt i).1 r
    have h₂ := tuple_read (pairAt i).2 r
    apply iff_of_true _ hz
    intro h
    simp only [hz,ite_false,hm] at h
    exact pair_different i r (LinearFreeProjectionGeometry.code_injective (h₁.symm.trans (h.trans h₂)))

theorem only_support (L fixed : ℕ) (D : Finset ℕ) (hD : D⊆range L) (i : LocalIndex D.card k) :
    let e := ambient L (SparseMiddleGradesRAM.encode D) fixed i
    differences (2^(k+1)) L e.1 e.2=D := by
  intro e
  ext z
  by_cases hz : z<L
  · simp only [differences,mem_sdiff,mem_range,hz,true_and,agreements_read _ _ _ _ _ hz]
    exact (different_support L _ fixed i (support_size D hD) ⟨z,hz⟩).trans
      (by simp [LinearChargedDescriptorsRAM.selected_eq_zero])
  · have hn : z∉D := fun h => hz (mem_range.mp (hD h))
    simp [differences,hz,hn]

abbrev Ticket (L k : ℕ) (D : Finset ℕ) := Fin ((2^(k+1))^(L-D.card)) × LocalIndex D.card k
def realizes (L k : ℕ) (D : Finset ℕ) (x y : ℕ) (t : Ticket L k D) :=
  ambient L (SparseMiddleGradesRAM.encode D) t.1.val t.2=(x,y) ∧ hitAt t.2

theorem rank_exists (m L r : ℕ) (hr : r<fixedCount m L) :
    ∃ i : Fin L,selected m i≠0 ∧ fixedCount m i=r := by
  induction L with
  | zero => simp [fixedCount] at hr
  | succ L ih =>
    by_cases he : r<fixedCount m L
    · obtain ⟨i,hi,hi'⟩ := ih he; exact ⟨i.castSucc,hi,hi'⟩
    · rw [fixedCount] at hr
      split at hr
      · omega
      · rename_i hh; exact ⟨Fin.last L,hh,by change fixedCount m L=r; omega⟩

theorem common_outside (q L mask x y : ℕ)
    (hc : ∀ i : Fin L, selected mask i=0 → digit q L x i=digit q L y i) :
    (project q mask L x).2=(project q mask L y).2 := by
  induction L generalizing x y with
  | zero => rfl
  | succ L ih =>
    have hn := ih (x/q) (y/q) (by
      intro i hi
      exact (digit_tail q x i.isLt).symm.trans ((hc i.castSucc hi).trans (digit_tail q y i.isLt)))
    by_cases h : selected mask L=0
    · have hlast := hc (Fin.last L) h
      have he : x%q=y%q := by simpa [digit] using hlast
      simp [project,h,hn,he]
    · simp [project,h,hn]

theorem unique_compressed (L k : ℕ) (D : Finset ℕ) (hD : D⊆range L) (fixed : Fin ((2^(k+1))^(L-D.card)))
    (x y : Tuple D.card (k+1)) (hne : ∀ i,x i≠y i) :
    let m := SparseMiddleGradesRAM.encode D
    let q := 2^(k+1)
    let X := weave q m L (tupleWord x) fixed
    let Y := weave q m L (tupleWord y) fixed
    ∃! t : Ticket L k D, realizes L k D X Y t := by
  intro m q X Y
  have hm := support_size D hD
  have proj (z : Tuple D.card (k+1)) (f : Fin (q^(L-D.card))) :
      project q m L (weave q m L (tupleWord z) f)=(tupleWord z,f.val) :=
    LinearChargedMembersRAM.project_weave q m L _ _ (Nat.two_pow_pos _) (hm.symm ▸ tuple_bound z) (hm.symm ▸ f.isLt)
  obtain ⟨i,⟨hi,hf⟩,hunique⟩ := local_unique x y hne
  refine ⟨(fixed,i),⟨?_,hf⟩,?_⟩
  · change (weave q m L (tupleWord (pairAt i).1) fixed,weave q m L (tupleWord (pairAt i).2) fixed)=(X,Y)
    rw [hi]
  · rintro ⟨f,t⟩ ⟨he,ht⟩
    have ha := congrArg (fun z : ℕ×ℕ => project q m L z.1) he
    have hb := congrArg (fun z : ℕ×ℕ => project q m L z.2) he
    change project q m L (weave q m L (tupleWord (pairAt t).1) f)=project q m L (weave q m L (tupleWord x) fixed) at ha
    change project q m L (weave q m L (tupleWord (pairAt t).2) f)=project q m L (weave q m L (tupleWord y) fixed) at hb
    rw [proj,proj] at ha hb
    have hinj : Function.Injective (@tupleWord D.card (k+1)) := fun _ _ eq => (tupleEquiv _ _).injective (Fin.ext eq)
    have h₁ := hinj (congrArg Prod.fst ha)
    have h₂ := hinj (congrArg Prod.fst hb)
    exact Prod.ext (Fin.ext (congrArg Prod.snd ha)) (hunique t ⟨Prod.ext h₁ h₂,ht⟩)

theorem unique_ticket (L k x y : ℕ) (hx : x<(2^(k+1))^L) (hy : y<(2^(k+1))^L) :
    let D := differences (2^(k+1)) L x y
    ∃! t : Ticket L k D,realizes L k D x y t := by
  intro D
  let q := 2^(k+1)
  let m := SparseMiddleGradesRAM.encode D
  have hq : 0<q := Nat.two_pow_pos _
  have hD : D⊆range L := Finset.sdiff_subset
  have hm : fixedCount m L=D.card := support_size D hD
  let px := project q m L x
  let py := project q m L y
  have bounds (z : ℕ) (hz : z<q^L) := LinearChargedDescriptorsRAM.project_bounds q m L z hq hz
  obtain ⟨hxx,hxf⟩ := bounds x hx
  obtain ⟨hyx,hyf⟩ := bounds y hy
  have Xw : px.1<q^D.card := hm ▸ hxx
  have Yw : py.1<q^D.card := hm ▸ hyx
  let X := (tupleEquiv D.card (k+1)).symm ⟨px.1,Xw⟩
  let Y := (tupleEquiv D.card (k+1)).symm ⟨py.1,Yw⟩
  have hX : tupleWord X=px.1 := congrArg (fun z : Fin (q^D.card) => z.val) ((tupleEquiv _ _).apply_symm_apply _)
  have hY : tupleWord Y=py.1 := congrArg (fun z : Fin (q^D.card) => z.val) ((tupleEquiv _ _).apply_symm_apply _)
  have hfixed : px.2=py.2 := common_outside q L m x y (by
    intro i hi
    have ho := (LinearChargedDescriptorsRAM.selected_eq_zero D i).mp hi
    apply (agreements_read q L x y i i.isLt).mp
    by_contra h; exact ho (mem_sdiff.mpr ⟨mem_range.mpr i.isLt,h⟩))
  let ff : Fin (q^(L-D.card)) := ⟨px.2,hm ▸ hxf⟩
  have xx : weave q m L (tupleWord X) ff=x := by rw [hX]; exact LinearChargedMembersRAM.weave_project _ _ _ _ hq hx
  have yy : weave q m L (tupleWord Y) ff=y := by
    change weave q m L (tupleWord Y) px.2=y
    rw [hY,hfixed]; exact LinearChargedMembersRAM.weave_project _ _ _ _ hq hy
  have hn (r : Fin D.card) : X r≠Y r := by
    obtain ⟨i,hi,hir⟩ := rank_exists m L r.val (hm.symm ▸ r.isLt)
    have hmem : i.val∈D := by simpa [m,LinearChargedDescriptorsRAM.selected_eq_zero] using hi
    have hne := (mem_sdiff.mp hmem).2
    intro h
    apply hne
    apply (agreements_read q L x y i i.isLt).mpr
    rw [←xx,←yy,LinearFreeProjectionGeometry.weave_digit _ _ _ _ _ _ hq i.isLt,
      LinearFreeProjectionGeometry.weave_digit _ _ _ _ _ _ hq i.isLt,if_neg hi,if_neg hi,hm,hir]
    exact (tuple_read X r).trans ((congrArg code h).trans (tuple_read Y r).symm)
  have ht := unique_compressed L k D hD ff X Y hn
  exact (congrArg₂ (fun u v => ∃! t : Ticket L k D,realizes L k D u v t) xx yy).mp ht

def scalar (i : LocalIndex s k) : ℂ :=
  let X := payload (s*k) i.2.2.1
  let spec := (LinearCoverLiveSpectrumRAM.spectra s k).look i.1.val (Tape.empty _)
  (run (FlatLabelConvolutionRAM.mix .left) ((s*k,1),spec,X)).val.look (FlatLabelConvolutionRAM.pack _ i.2.2.2) 0

def contribution (L k : ℕ) (D : Finset ℕ) (x y : ℕ) (t : Ticket L k D) : ℂ :=
  let i := t.2
  let E := fun dst => members (roundIndex i.1) (active_round i.1) L (SparseMiddleGradesRAM.encode D) t.1.val i.2.1 dst
  let u := ((E false).look (FlatLabelConvolutionRAM.pack _ i.2.2.1) (0,Tape.empty _)).1
  let v := ((E true).look (FlatLabelConvolutionRAM.pack _ i.2.2.2) (0,Tape.empty _)).1
  if (u,v)=(x,y) then scalar i else 0

theorem contribution_eq (L k : ℕ) (D : Finset ℕ) (x y : ℕ) (t : Ticket L k D) :
    contribution L k D x y t=if realizes L k D x y t then 1 else 0 := by
  dsimp only [contribution]
  rw [emitted_pair L (SparseMiddleGradesRAM.encode D) t.1.val t.2,show scalar t.2 = _ from spectrum_entry t.2]
  unfold realizes
  split_ifs <;> simp_all

theorem support_sum (L k x y : ℕ) (D : Finset ℕ) (hD : D⊆range L) (hx : x<(2^(k+1))^L) (hy : y<(2^(k+1))^L) :
    (∑ t : Ticket L k D,contribution L k D x y t)=if D=differences (2^(k+1)) L x y then 1 else 0 := by
  classical
  simp_rw [contribution_eq]
  by_cases h : D=differences (2^(k+1)) L x y
  · subst D
    obtain ⟨t,ht,hu⟩ := unique_ticket L k x y hx hy
    rw [Finset.sum_eq_single t (fun b _ hb => if_neg (fun h' => hb (hu b h'))) (by simp)]
    simp [ht]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro t _
    apply if_neg
    rintro ⟨he,_⟩
    have hs := only_support L t.1.val D hD t.2
    simp only at hs
    rw [he] at hs
    exact h hs.symm

def correction (L k x y : ℕ) : ℂ :=
  ∑ D ∈ (range L).powerset, if Odd D.card then
    (-LinearChargedCoefficientsRAM.P L D.card)*(∑ t : Ticket L k D,contribution L k D x y t) else 0

theorem correction_eq (L k x y : ℕ) (hx : x<(2^(k+1))^L) (hy : y<(2^(k+1))^L) :
    correction L k x y=if Odd (L-(agreements (2^(k+1)) L x y).card) then
      -LinearChargedCoefficientsRAM.P L (L-(agreements (2^(k+1)) L x y).card) else 0 := by
  classical
  let D := differences (2^(k+1)) L x y
  have hD : D⊆range L := sdiff_subset
  have hn : D.card=L-(agreements (2^(k+1)) L x y).card := by
    rw [show D=range L \ _ from rfl,card_sdiff_of_subset (LinearChargedPencil.matches_subset ..),card_range]
  unfold correction
  rw [Finset.sum_eq_single D]
  · rw [support_sum L k x y D hD hx hy,if_pos (show D=differences _ _ _ _ from rfl),mul_one,hn]
  · intro B hB hne
    rw [support_sum L k x y B (mem_powerset.mp hB) hx hy,if_neg hne,mul_zero]
    simp
  · simp [mem_powerset.mpr hD]

/-- The charged equal-coordinate weights and the numerically routed
first-cover spectrum coefficients give the identity on all physical labels. -/
theorem pencil (L k x y : ℕ) (hx : x<(2^(k+1))^L) (hy : y<(2^(k+1))^L) :
    let q := 2^(k+1)
    (∑ t ∈ range (L/2+1), ((((range L).powersetCard t).filter (fun D =>
      (project q (SparseMiddleGradesRAM.encode D) L x).1=(project q (SparseMiddleGradesRAM.encode D) L y).1)).card:ℂ)
        *LinearChargedCoefficientsRAM.coeff L t)+correction L k x y=if x=y then 1 else 0 := by
  intro q
  rw [correction_eq L k x y hx hy]
  exact LinearChargedPencil.pencil q L x y (Nat.two_pow_pos _) hx hy

/-- The same support/round/outside/colour used in the coefficient sum
has its unique support rank and a concrete mixed-radix descriptor address
in the output of the fixed RAM compiler. -/
theorem emitted_descriptor {L k : ℕ} (D : Finset ℕ) (hD : D⊆range L) (hs : Odd D.card) (t : Ticket L k D) :
    ∃ u : Fin (LinearFreeDescriptorsRAM.oddCount L), ∃ g : Fin (SparseMiddleGradesRAM.grade L D.card).len,
      2*u.val+1=D.card ∧
      let s := D.card
      let j := t.2.1.val
      let c := FlatLabelConvolutionRAM.pack _ t.2.2.1
      let F := LinearFreeDescriptorsRAM.outside L k s
      let key := LinearFreeDescriptorsRAM.rank (live s k) F (2^s) g.val j t.1.val c
      let A := (run LinearFreeDescriptorsRAM.compile (L,k)).val.look u.val LinearFreeDescriptorsRAM.Output.blank
      key<FreePlanBankRAM.rowCount L k s ∧ A.2.look key LinearFreeDescriptorsRAM.Descriptor.blank=
        ((SparseMiddleGradesRAM.encode D,j),t.1.val,c) := by
  obtain ⟨u,hu⟩ := hs
  have hsize := Finset.card_le_card hD
  rw [card_range] at hsize
  have hl : u<LinearFreeDescriptorsRAM.oddCount L := by
    dsimp [LinearFreeDescriptorsRAM.oddCount]; omega
  obtain ⟨g,hg,_⟩ := LinearFreeDescriptorsRAM.support_rank D hD rfl
  refine ⟨⟨u,hl⟩,g,hu.symm,?_⟩
  dsimp only
  let n := D.card
  let c := FlatLabelConvolutionRAM.pack D.card t.2.2.1
  let F := LinearFreeDescriptorsRAM.outside L k D.card
  have hf : t.1.val<F := by simpa only [F,LinearFreeDescriptorsRAM.outside,LinearFreeDescriptorsRAM.fixedBits,pow_mul] using t.1.isLt
  have hc := FlatLabelConvolutionRAM.pack_lt D.card t.2.2.1
  have hgg : g.val<L.choose D.card := by simpa only [SparseMiddleGradesRAM.grade_len] using g.isLt
  have hread := LinearFreeDescriptorsRAM.compile_read L k u g.val t.2.1.val t.1.val c hl
    (hu ▸ hgg) (hu ▸ t.2.1.isLt) (hu ▸ hf) (hu ▸ hc)
  rw [←hu] at hread
  dsimp only at hread
  rw [hg] at hread
  refine ⟨?_,hread⟩
  exact LinearFreeDescriptorsRAM.rank_lt (G:=(SparseMiddleGradesRAM.grade L D.card).len) g.isLt t.2.1.isLt hf hc

open FreeRectangleCacheRAM (Result)
open LinearFreeEndpointBanksRAM (numberedEndpoint lookup)
open LinearFreeChartNumbering (Proper)
open LinearFreeEndpointBanksRAM (Orthogonal)
open AdaptiveProductChart (Anchors)
open LinearFreeDescriptorsRAM (oddCount outside rank)

/-- The four cache fields consulted by the physical scalar convolution. -/
def fields (Y : Result.T) (u v : ℕ) :=
  ((Y.2.2.1.1.look u FreeRectangleEndpointsRAM.Descriptor.blank).1,Y.1.look v 0,Y.2.1.2,Y.2.2.2.1)

theorem fields_numbered {L a n₁ n₂ : ℕ} (ha : Even a) (m f V s : ℕ) (norm : ℂ) (P : Tape ℂ)
    (I : LinearFreeMembersRAM.Input.T) (v₁ : Fin n₁ → Anchors L a) (v₂ : Fin n₂ → Anchors L a)
    (id₁ : Fin n₁ → ℕ) (id₂ : Fin n₂ → ℕ)
    (hp : Proper L (a+2) (ChargedFrameBanksRAM.words v₂ id₂))
    (h₁ : ∀ i,Orthogonal ha (ChargedFrameBanksRAM.words v₂ id₂) hp false (v₁ i))
    (h₂ : ∀ i,Orthogonal ha (ChargedFrameBanksRAM.words v₂ id₂) hp true (v₂ i))
    (wp cp : ℕ) (hprep : (run LinearFreeChartSetupRAM.prepare I).OK
      (LinearFreeChartSetupRAM.banks L (a+2) (ChargedFrameBanksRAM.words v₁ id₁) (ChargedFrameBanksRAM.words v₂ id₂)) wp cp)
    (u : Fin n₁) (v : Fin n₂) :
    let Y := (run FreeRectangleCacheRAM.compile (FreeRectangleCacheRAM.packet m (LinearAuxiliaryNativeRAM.width L a) f V s norm P I)).val
    fields Y u v=(id₁ u,id₂ v,norm*(-P.look s 0),I.2.1.2.look I.2.2.1.2 (Tape.empty ℂ)) := by
  intro Y
  let T := ChargedFrameBanksRAM.words v₂ id₂
  let B := LinearFreeChartSetupRAM.banks L (a+2) (ChargedFrameBanksRAM.words v₁ id₁) T
  let S := B.1
  let D := B.2
  let e (i : Fin n₁) := numberedEndpoint ha T hp false (v₁ i) (h₁ i)
  let d (i : Fin n₂) := numberedEndpoint ha T hp true (v₂ i) (h₂ i)
  have hs (i : Fin S.len) : lookup S i.val=(id₁ i,(e i).plan) :=
    LinearFreeEndpointBanksRAM.numbered_read ha T hp false v₁ id₁ h₁ i
  have hd (i : Fin D.len) : lookup D i.val=(id₂ i,(d i).plan) :=
    LinearFreeEndpointBanksRAM.numbered_read ha T hp true v₂ id₂ h₂ i
  let aux := LinearAuxiliaryNativeRAM.width L a
  have hm := LinearFreeEndpointBanksRAM.physical_ok ha m f S D e d
    (fun i => congrArg Prod.snd (hs i)) (fun i => congrArg Prod.snd (hd i))
  have hh := (FreeRectangleCacheRAM.compile_ok m aux f V s norm P I S D _ _ _ _ _ hprep hm).result
  unfold fields
  dsimp only [Y]
  rw [hh]
  change (((LinearFreeEndpointBanksRAM.endpointTape S false _).look u.val FreeRectangleEndpointsRAM.Descriptor.blank).1,
    (Tape.tab D.len (fun i => (lookup D i).1)).look v.val 0,_,_) = _
  rw [LinearFreeEndpointBanksRAM.endpointTape,Tape.look_tab,if_pos (show u.val<S.len from u.isLt),
    Tape.look_tab,if_pos (show v.val<D.len from v.isLt),hs u,hd v]
  rfl

def cacheAt (L k m aux f V : ℕ) (norm : ℂ) (P : Tape ℂ) (layer key : ℕ) :=
  (((run FreePlanBankRAM.compile (FreePlanBankRAM.input L k m aux f V norm P)).val).look layer (Tape.empty _)).look key Result.blank

/-- The full plan-bank program stores the two global endpoint IDs, the
negative normalized physical weight, and the round spectrum at this exact
descriptor address. Both row arguments are physical spectrum row numbers. -/
theorem cache_at {L a k : ℕ} (ha : Even a) (hq : a+2=2^(k+1)) (m f V : ℕ) (norm : ℂ) (P : Tape ℂ)
    (u g j b c : ℕ) (hu : u<oddCount L) (hg : g<L.choose (2*u+1)) (hj : j<live (2*u+1) k)
    (hb : b<outside L k (2*u+1)) (hc : c<2^(2*u+1)) (r t : Fin (2^((2*u+1)*k))) :
    let s := 2*u+1
    let key := rank (live s k) (outside L k s) (2^s) g j b c
    let Y := cacheAt L k m (L*a+1) f V norm P u key
    let J : Round s k := ⟨j,hj.trans_le (LinearFreeDescriptorsRAM.live_le s k)⟩
    let hJ := (LinearFreeDescriptorsRAM.lt_live_iff J).mp hj
    let mask := (SparseMiddleGradesRAM.grade L s).look g 0
    let E := fun dst => LinearFreeMembersRAM.endpoint dst (2^(k+1)) L mask b c (LinearFreeMembersRAM.Z J hJ)
    fields Y r t=(((E false).look r.val (0,Tape.empty _)).1,((E true).look t.val (0,Tape.empty _)).1,
      norm*(-P.look s 0),(LinearCoverLiveSpectrumRAM.spectra s k).look j (Tape.empty _)) := by
  intro s key Y J hJ mask E
  let n := 2^(s*k)
  let X := LinearFreeDescriptorsRAM.output L k s
  let stage := (run LinearFreeDescriptorsRAM.compile (L,k)).val.look u LinearFreeDescriptorsRAM.Output.blank
  let I : LinearFreeMembersRAM.Input.T := ((L,k),stage.1,stage.2.look key LinearFreeDescriptorsRAM.Descriptor.blank)
  have hx : stage=X := by
    dsimp only [stage]
    rw [(LinearFreeDescriptorsRAM.compile_ok L k).result,LinearFreeDescriptorsRAM.family,Tape.look_tab,if_pos hu]
  have hkey : key<FreePlanBankRAM.rowCount L k s := LinearFreeDescriptorsRAM.rank_lt
    (G:=(SparseMiddleGradesRAM.grade L s).len) (by simpa [SparseMiddleGradesRAM.grade_len,s] using hg) hj hb hc
  have hrow : Y=(run FreeRectangleCacheRAM.compile (FreeRectangleCacheRAM.packet m (L*a+1) f V s norm P I)).val := by
    dsimp only [Y,cacheAt]
    rw [(FreePlanBankRAM.compile_ok L a k m f V ha hq norm P).result,FreePlanBankRAM.bank,Tape.look_tab,if_pos hu,
      Tape.look_tab,if_pos hkey]
    dsimp only [FreePlanBankRAM.row,I]
    rw [hx]
  let id := fun dst (i : Fin n) => ((E dst).look i.val (0,Tape.empty _)).1
  let v := fun dst (i : Fin n) => ChargedFrameWordsRAM.anchors a L (id dst i)
  have hs : Odd s := ⟨u,rfl⟩
  obtain ⟨he,hp,hL,hR⟩ := LinearFreePrefixGeometry.occupied (L:=L) ha hs hq g j b c hg hj hc
  have hp' := FreeRectangleCacheRAM.charts_at L k u g j b c hu hg hj hb hc
  change (run LinearFreeChartSetupRAM.prepare I).OK (LinearFreeChartSetupRAM.banks L (2^(k+1)) (E false) (E true)) _ _ at hp'
  have sl : E false=ChargedFrameBanksRAM.words (v false) (id false) := he false
  have sr : E true=ChargedFrameBanksRAM.words (v true) (id true) := he true
  rw [←hq,sl,sr] at hp'
  have hdata := fields_numbered ha m f V s norm P I (v false) (v true) (id false) (id true) hp hL hR _ _ hp' r t
  have hdesc : stage.2.look key LinearFreeDescriptorsRAM.Descriptor.blank=((mask,j),b,c) :=
    LinearFreeDescriptorsRAM.compile_read L k u g j b c hu hg hj hb hc
  have hspec : I.2.1.2.look I.2.2.1.2 (Tape.empty ℂ)=(LinearCoverLiveSpectrumRAM.spectra s k).look j (Tape.empty _) := by
    change stage.1.2.look (stage.2.look key LinearFreeDescriptorsRAM.Descriptor.blank).1.2 _=_
    rw [hdesc,hx]; rfl
  rw [hrow]; exact hdata.trans (by rw [hspec])

def supports (L : ℕ) := (range L).powerset.filter fun D => Odd D.card
abbrev Terms (L k : ℕ) := (S : ↥(supports L)) × Ticket L k S.val
abbrev Positions (L k : ℕ) := (u : Fin (oddCount L)) ×
  Fin (FreePlanBankRAM.rowCount L k (2*u.val+1)) × Fin (2^((2*u.val+1)*k)) × Fin (2^((2*u.val+1)*k))

theorem subset {L : ℕ} (D : ↥(supports L)) : D.val⊆range L := mem_powerset.mp (mem_filter.mp D.property).1
theorem index_size {L : ℕ} (D : ↥(supports L)) : 2*(D.val.card/2)+1=D.val.card := by
  obtain ⟨a,h⟩ := (mem_filter.mp D.property).2; omega
def level {L : ℕ} (D : ↥(supports L)) : Fin (oddCount L) :=
  ⟨D.val.card/2,by
    have h := Finset.card_le_card (subset D)
    rw [card_range] at h
    have := index_size D; dsimp [oddCount]; omega⟩
def supportRank {L : ℕ} (D : ↥(supports L)) := (LinearFreeDescriptorsRAM.support_rank D.val (subset D) rfl).choose
theorem supportRank_read {L : ℕ} (D : ↥(supports L)) :
    (SparseMiddleGradesRAM.grade L D.val.card).look (supportRank D).val 0=SparseMiddleGradesRAM.encode D.val :=
  (LinearFreeDescriptorsRAM.support_rank D.val (subset D) rfl).choose_spec.1

def keyOf {L k : ℕ} (D : ↥(supports L)) (t : Ticket L k D.val) :=
  rank (live D.val.card k) (outside L k D.val.card) (2^D.val.card) (supportRank D).val t.2.1.val t.1.val
    (FlatLabelConvolutionRAM.pack _ t.2.2.1)
theorem key_bound {L k : ℕ} (D : ↥(supports L)) (t : Ticket L k D.val) :
    keyOf D t<FreePlanBankRAM.rowCount L k D.val.card :=
  LinearFreeDescriptorsRAM.rank_lt (G:=(SparseMiddleGradesRAM.grade L D.val.card).len) (supportRank D).isLt t.2.1.isLt
    (by simpa only [outside,LinearFreeDescriptorsRAM.fixedBits,pow_mul] using t.1.isLt) (FlatLabelConvolutionRAM.pack_lt ..)

def address {L k : ℕ} (t : Terms L k) : Positions L k :=
  let D := t.1
  let u := level D
  have hu : 2*u.val+1=D.val.card := index_size D
  ⟨u,⟨keyOf D t.2,hu.symm ▸ key_bound D t.2⟩,
    ⟨FlatLabelConvolutionRAM.pack _ t.2.2.2.2.1,by rw [hu]; exact FlatLabelConvolutionRAM.pack_lt _ _⟩,
    ⟨FlatLabelConvolutionRAM.pack _ t.2.2.2.2.2,by rw [hu]; exact FlatLabelConvolutionRAM.pack_lt _ _⟩⟩

def descOf {L k : ℕ} (p : Positions L k) :=
  (((run LinearFreeDescriptorsRAM.compile (L,k)).val.look p.1.val LinearFreeDescriptorsRAM.Output.blank).2).look p.2.1.val LinearFreeDescriptorsRAM.Descriptor.blank
theorem descOf_address {L k : ℕ} (t : Terms L k) :
    descOf (address t)=((SparseMiddleGradesRAM.encode t.1.val,t.2.2.1.val),t.2.1.val,FlatLabelConvolutionRAM.pack _ t.2.2.2.1) := by
  obtain ⟨D,t⟩ := t
  have hu : 2*(level D).val+1=D.val.card := index_size D
  have hg : (supportRank D).val<L.choose D.val.card := by simpa only [SparseMiddleGradesRAM.grade_len] using (supportRank D).isLt
  have hf : t.1.val<outside L k D.val.card := by simpa only [outside,LinearFreeDescriptorsRAM.fixedBits,pow_mul] using t.1.isLt
  have he := LinearFreeDescriptorsRAM.compile_read L k (level D).val (supportRank D).val t.2.1.val t.1.val
    (FlatLabelConvolutionRAM.pack _ t.2.2.1) (level D).isLt (hu.symm ▸ hg) (hu.symm ▸ t.2.1.isLt)
      (hu.symm ▸ hf) (hu.symm ▸ FlatLabelConvolutionRAM.pack_lt ..)
  dsimp only at he
  rw [hu,supportRank_read] at he
  exact he

theorem bits_inj (n : ℕ) {u v : Bits (Fin n)} (h : FlatLabelConvolutionRAM.pack n u=FlatLabelConvolutionRAM.pack n v) : u=v :=
  (FlatLabelConvolutionRAM.packEquiv n).injective (Fin.ext h)

theorem address_injective (L k : ℕ) : Function.Injective (@address L k) := by
  rintro ⟨D,t⟩ ⟨E,s⟩ he
  have hh := (descOf_address ⟨D,t⟩).symm.trans ((congrArg descOf he).trans (descOf_address ⟨E,s⟩))
  have hd : D=E := Subtype.ext (Finset.geomSum_injective (by decide : 2≤2) (congrArg (fun a : LinearFreeDescriptorsRAM.Descriptor.T => a.1.1) hh))
  subst E
  have f : t.1=s.1 := Fin.ext (congrArg (fun a : LinearFreeDescriptorsRAM.Descriptor.T => a.2.1) hh)
  have j : t.2.1=s.2.1 := Fin.ext (congrArg (fun a : LinearFreeDescriptorsRAM.Descriptor.T => a.1.2) hh)
  have c : t.2.2.1=s.2.2.1 := bits_inj _ (congrArg (fun a : LinearFreeDescriptorsRAM.Descriptor.T => a.2.2) hh)
  have u : t.2.2.2.1=s.2.2.2.1 := bits_inj _ (congrArg (fun p : Positions L k => p.2.2.1.val) he)
  have v : t.2.2.2.2=s.2.2.2.2 := bits_inj _ (congrArg (fun p : Positions L k => p.2.2.2.val) he)
  exact congrArg (Sigma.mk D) (Prod.ext f (Prod.ext j (Prod.ext c (Prod.ext u v))))

theorem grade_mask {L s g : ℕ} (hg : g<(SparseMiddleGradesRAM.grade L s).len) :
    ∃ D : Finset ℕ,D⊆range L ∧ D.card=s ∧ SparseMiddleGradesRAM.encode D=(SparseMiddleGradesRAM.grade L s).look g 0 := by
  open SparseMiddleGradesRAM in
    change g<(masks L s).length at hg
    obtain ⟨D,hD,he⟩ := List.mem_map.mp (List.getElem_mem (l:=masks L s) (n:=g) hg)
    exact ⟨D,((mem_subsets L s D).mp hD).1,((mem_subsets L s D).mp hD).2,
      by simpa [SparseMiddleGradesRAM.grade,tape,Tape.look_tab,hg] using he⟩

theorem position_ext {L k : ℕ} {a b : Positions L k} (u : a.1.val=b.1.val) (key : a.2.1.val=b.2.1.val)
    (src : a.2.2.1.val=b.2.2.1.val) (dst : a.2.2.2.val=b.2.2.2.val) : a=b := by
  obtain ⟨i,a⟩ := a; obtain ⟨j,b⟩ := b
  have e : i=j := Fin.ext u; subst j
  exact congrArg (Sigma.mk i) (Prod.ext (Fin.ext key) (Prod.ext (Fin.ext src) (Fin.ext dst)))

theorem address_surjective (L k : ℕ) : Function.Surjective (@address L k) := by
  rintro ⟨u,idx,r,t⟩
  let s := 2*u.val+1
  obtain ⟨g,hg,j,hj,b,hb,c,hc,he⟩ := LinearFreeDescriptorsRAM.bank_complete (SparseMiddleGradesRAM.grade L s)
    (live s k) (outside L k s) (2^s) idx.val idx.isLt
  obtain ⟨D,hD,hsize,hmask⟩ := grade_mask hg
  let S : ↥(supports L) := ⟨D,mem_filter.mpr ⟨mem_powerset.mpr hD,⟨u.val,hsize⟩⟩⟩
  have hs : S.val.card=s := hsize
  let j' : Fin (live S.val.card k) := ⟨j,hs.symm ▸ hj⟩
  let b' : Fin ((2^(k+1))^(L-S.val.card)) := ⟨b,by simpa only [hs,←pow_mul,outside,LinearFreeDescriptorsRAM.fixedBits] using hb⟩
  let c' : Fin (2^S.val.card) := ⟨c,hs.symm ▸ hc⟩
  let r' : Fin (2^(S.val.card*k)) := ⟨r.val,hs.symm ▸ r.isLt⟩
  let t' : Fin (2^(S.val.card*k)) := ⟨t.val,hs.symm ▸ t.isLt⟩
  let T : Terms L k := ⟨S,b',j',(FlatLabelConvolutionRAM.packEquiv _).symm c',
    (FlatLabelConvolutionRAM.packEquiv _).symm r',(FlatLabelConvolutionRAM.packEquiv _).symm t'⟩
  have hgg : g<(SparseMiddleGradesRAM.grade L S.val.card).len := hs.symm ▸ hg
  have hrank : (supportRank S).val=g := by
    apply SparseMiddleGradesRAM.grade_unique L S.val.card _ (supportRank S).isLt _ hgg
    rw [supportRank_read,hs]; exact hmask
  have inv (n : ℕ) (v : Fin (2^n)) : FlatLabelConvolutionRAM.pack n ((FlatLabelConvolutionRAM.packEquiv n).symm v)=v.val :=
    congrArg Fin.val ((FlatLabelConvolutionRAM.packEquiv n).apply_symm_apply v)
  refine ⟨T,position_ext ?_ ?_ (inv _ r') (inv _ t')⟩
  · change S.val.card/2=u.val; rw [hs]; dsimp [s]; omega
  · change rank (live S.val.card k) (outside L k S.val.card) (2^S.val.card) (supportRank S).val j b
      (FlatLabelConvolutionRAM.pack _ ((FlatLabelConvolutionRAM.packEquiv _).symm c'))=idx.val
    rw [inv,hrank]
    change rank (live S.val.card k) (outside L k S.val.card) (2^S.val.card) g j b c=idx.val
    rw [hs]; exact he.symm

def addressing (L k : ℕ) : Terms L k ≃ Positions L k := Equiv.ofBijective address ⟨address_injective L k,address_surjective L k⟩

theorem ticket_fields {L a k s : ℕ} (ha : Even a) (hq : a+2=2^(k+1)) (m f V : ℕ) (norm : ℂ) (P : Tape ℂ)
    (i : LocalIndex s k) (u g b : ℕ) (eqs : 2*u+1=s) (hu : u<oddCount L) (hg : g<L.choose s) (hb : b<outside L k s) :
    let mask := (SparseMiddleGradesRAM.grade L s).look g 0
    let key := rank (live s k) (outside L k s) (2^s) g i.1.val b (FlatLabelConvolutionRAM.pack _ i.2.1)
    let Y := cacheAt L k m (L*a+1) f V norm P u key
    fields Y (FlatLabelConvolutionRAM.pack _ i.2.2.1) (FlatLabelConvolutionRAM.pack _ i.2.2.2)=
      ((ambient L mask b i).1,(ambient L mask b i).2,norm*(-P.look s 0),(LinearCoverLiveSpectrumRAM.spectra s k).look i.1.val (Tape.empty _)) := by
  subst s
  intro mask key Y
  have rc := cache_at ha hq m f V norm P u g i.1.val b (FlatLabelConvolutionRAM.pack _ i.2.1) hu hg i.1.isLt hb
    (FlatLabelConvolutionRAM.pack_lt ..) ((FlatLabelConvolutionRAM.packEquiv _) i.2.2.1) ((FlatLabelConvolutionRAM.packEquiv _) i.2.2.2)
  have he := emitted_pair L mask b i
  exact rc.trans (congrArg (fun z : ℕ × ℕ => (z.1,z.2,norm*(-P.look (2*u+1) 0),
    (LinearCoverLiveSpectrumRAM.spectra (2*u+1) k).look i.1.val (Tape.empty _))) he)

def entryValue (x y ell r t : ℕ) (z : ℕ × ℕ × ℂ × Tape ℂ) : ℂ :=
  if (z.1,z.2.1)=(x,y) then z.2.2.1*(run (FlatLabelConvolutionRAM.mix .left)
    ((ell,1),z.2.2.2,Tape.tab (2^ell) (fun n => if n=r then 1 else 0))).val.look t 0 else 0

/-- Exact signed scalar read from one position in the generated physical
free bank, with the product table obtained from the numeric coefficient program. -/
def physicalValue (L a k m f V : ℕ) (norm : ℂ) (x y : ℕ) (p : Positions L k) : ℂ :=
  let s := 2*p.1.val+1
  let P := (run ChargedPlanBankRAM.compile ((L,a),m,f)).val.1
  let Y := cacheAt L k m (L*a+1) f V norm P p.1.val p.2.1.val
  entryValue x y (s*k) p.2.2.1.val p.2.2.2.val (fields Y p.2.2.1.val p.2.2.2.val)

theorem physicalValue_address {L a k : ℕ} (ha : Even a) (hq : a+2=2^(k+1)) (m f V : ℕ) (norm : ℂ)
    (x y : ℕ) (t : Terms L k) :
    physicalValue L a k m f V norm x y (address t)=norm*(-LinearChargedCoefficientsRAM.P L t.1.val.card*contribution L k t.1.val x y t.2) := by
  rcases t with ⟨D,ff,i⟩
  let g := (supportRank D).val
  let u := (level D).val
  let key := keyOf D (ff,i)
  let P := (run ChargedPlanBankRAM.compile ((L,a),m,f)).val.1
  let Y := cacheAt L k m (L*a+1) f V norm P u key
  let A := ambient L (SparseMiddleGradesRAM.encode D.val) ff.val i
  let r := FlatLabelConvolutionRAM.pack _ i.2.2.1
  let v := FlatLabelConvolutionRAM.pack _ i.2.2.2
  let N := D.val.card
  have hn : N≤L := by simpa only [card_range] using Finset.card_le_card (subset D)
  have hP : P.look N 0=LinearChargedCoefficientsRAM.P L N := by
    dsimp only [P]; rw [(ChargedPlanBankRAM.compile_ok L a m f ha).result]
    simp [LinearChargedCoefficientsRAM.products,Tape.look_tab,show N<L+1 by omega]
  have hsize : 2*u+1=N := index_size D
  have hg : g<L.choose N := by simpa only [g,N,SparseMiddleGradesRAM.grade_len] using (supportRank D).isLt
  have hfields := ticket_fields ha hq m f V norm P i u g ff.val hsize (level D).isLt hg
    (by simpa only [outside,LinearFreeDescriptorsRAM.fixedBits,pow_mul] using ff.isLt)
  dsimp only at hfields
  rw [supportRank_read D] at hfields
  change fields Y r v=(A.1,A.2,norm*(-P.look N 0),_) at hfields
  change entryValue x y ((2*u+1)*k) r v (fields Y r v)=norm*(-LinearChargedCoefficientsRAM.P L N*contribution L k D.val x y (ff,i))
  rw [hfields,hP,hsize,contribution_eq]
  unfold entryValue
  change (if (A.1,A.2)=(x,y) then norm*(-LinearChargedCoefficientsRAM.P L N)*scalar i else 0) = _
  rw [show scalar i = _ from spectrum_entry i]
  have he : realizes L k D.val x y (ff,i) ↔ A=(x,y) ∧ hitAt i := Iff.rfl
  simp only [he,Prod.mk.eta]
  by_cases hA : A=(x,y) <;> by_cases hH : hitAt i <;> simp [hA,hH]

/-- Summation over the row numbers present in the complete RAM output,
including the true negative cache multiplier and generated scalar spectra. -/
theorem physical_correction {L a k : ℕ} (ha : Even a) (hq : a+2=2^(k+1)) (m f V : ℕ) (norm : ℂ) (x y : ℕ) :
    (∑ p : Positions L k,physicalValue L a k m f V norm x y p)=norm*correction L k x y := by
  let w := fun (t : Terms L k) => norm*(-LinearChargedCoefficientsRAM.P L t.1.val.card*contribution L k t.1.val x y t.2)
  have he := Fintype.sum_equiv (addressing L k) w (physicalValue L a k m f V norm x y)
    (fun t => (physicalValue_address ha hq m f V norm x y t).symm)
  rw [←he]
  dsimp only [w]; rw [←Finset.mul_sum]
  congr 1
  rw [Fintype.sum_sigma]
  simp only [←Finset.mul_sum]
  rw [Finset.sum_coe_sort (supports L) (fun D => -LinearChargedCoefficientsRAM.P L D.card*∑ t : Ticket L k D,contribution L k D x y t)]
  exact Finset.sum_filter _ _

/-- The actual packed free-plan sum cancels the emitted charged pencil off
the diagonal and gives the supplied normalization on equal global labels. -/
theorem physical_pencil {L a k : ℕ} (ha : Even a) (hq : a+2=2^(k+1)) (m f V : ℕ) (norm : ℂ) (x y : ℕ)
    (hx : x<(2^(k+1))^L) (hy : y<(2^(k+1))^L) :
    let q := 2^(k+1)
    norm*(∑ t ∈ range (L/2+1), ((((range L).powersetCard t).filter (fun D =>
      (project q (SparseMiddleGradesRAM.encode D) L x).1=(project q (SparseMiddleGradesRAM.encode D) L y).1)).card:ℂ)
      * ((run LinearChargedCoefficientsRAM.compile L).val.2.look t 0))+
      (∑ p : Positions L k,physicalValue L a k m f V norm x y p)=if x=y then norm else 0 := by
  intro q
  let count (t : ℕ) : ℂ := ((((range L).powersetCard t).filter (fun D =>
    (project q (SparseMiddleGradesRAM.encode D) L x).1=(project q (SparseMiddleGradesRAM.encode D) L y).1)).card:ℂ)
  have h (t : ℕ) (ht : t∈range (L/2+1)) : (run LinearChargedCoefficientsRAM.compile L).val.2.look t 0=LinearChargedCoefficientsRAM.coeff L t := by
    rw [(LinearChargedCoefficientsRAM.compile_ok L).result]
    simp [LinearChargedCoefficientsRAM.coefficients,Tape.look_tab,mem_range.mp ht]
  have hs : (∑ t ∈ range (L/2+1),count t*((run LinearChargedCoefficientsRAM.compile L).val.2.look t 0))=
      ∑ t ∈ range (L/2+1),count t*LinearChargedCoefficientsRAM.coeff L t :=
    Finset.sum_congr rfl (fun i hi => congrArg (count i*·) (h i hi))
  change norm*(∑ t ∈ range (L/2+1),count t*_)+(∑ p : Positions L k,physicalValue L a k m f V norm x y p)=_
  rw [hs,physical_correction ha hq,←mul_add]
  have hp := pencil L k x y hx hy
  change (∑ t ∈ range (L/2+1),count t*_)+correction L k x y=_ at hp
  rw [hp]
  split <;> simp

def paidRank (L t : ℕ) (D : ↥((range L).powersetCard t)) : Fin (L.choose t) :=
  let g := (LinearFreeDescriptorsRAM.support_rank D.val (mem_powersetCard.mp D.property).1 (mem_powersetCard.mp D.property).2).choose
  ⟨g.val,(SparseMiddleGradesRAM.grade_len L t) ▸ g.isLt⟩
theorem paidRank_read (L t : ℕ) (D : ↥((range L).powersetCard t)) :
    (SparseMiddleGradesRAM.grade L t).look (paidRank L t D).val 0=SparseMiddleGradesRAM.encode D.val :=
  (LinearFreeDescriptorsRAM.support_rank D.val (mem_powersetCard.mp D.property).1 (mem_powersetCard.mp D.property).2).choose_spec.1
def paidRanks (L t : ℕ) : ↥((range L).powersetCard t) ≃ Fin (L.choose t) :=
  Equiv.ofBijective (paidRank L t) ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
    intro A B he
    apply Subtype.ext
    apply Finset.geomSum_injective (by decide : 2≤2)
    exact (paidRank_read L t A).symm.trans ((congrArg (fun z : Fin (L.choose t) => (SparseMiddleGradesRAM.grade L t).look z.val 0) he).trans (paidRank_read L t B)),
    by simp⟩)
def paidAddress (q L t : ℕ) : (↥((range L).powersetCard t) × Fin (q^t)) ≃ Fin (LinearChargedDescriptorsRAM.total q L t) :=
  ((paidRanks L t).prodCongr (Equiv.refl _)).trans finProdFinEquiv

def occurs (M : Tape ℕ) (x : ℕ) := ∃ r : Fin M.len,M.look r.val 0=x
theorem member_key (q L t x : ℕ) (D : ↥((range L).powersetCard t)) (b : Fin (q^t)) (hq : 0<q) (hx : x<q^L) :
    occurs (LinearChargedDescriptorsRAM.members q L t (paidAddress q L t (D,b)).val) x ↔
      (project q (SparseMiddleGradesRAM.encode D.val) L x).1=b.val := by
  let M := SparseMiddleGradesRAM.encode D.val
  let i := (paidAddress q L t (D,b)).val
  have he : i=b.val+q^t*(paidRank L t D).val := rfl
  have hmask : LinearChargedDescriptorsRAM.maskAt q L t i=M := by
    unfold LinearChargedDescriptorsRAM.maskAt
    rw [he,Nat.add_comm,Nat.mul_add_div (pow_pos hq _),Nat.div_eq_of_lt b.isLt,Nat.add_zero]
    exact paidRank_read L t D
  have hb : i%q^t=b.val := by simp [he,Nat.mod_eq_of_lt b.isLt]
  have hs : fixedCount M L=t := (support_size D.val (mem_powersetCard.mp D.property).1).trans (mem_powersetCard.mp D.property).2
  change occurs (LinearChargedDescriptorsRAM.members q L t i) x ↔ _
  rw [LinearChargedDescriptorsRAM.members,hmask,hb]
  constructor
  · rintro ⟨r,hr⟩
    have hrl : r.val<q^(L-t) := r.isLt
    rw [Tape.look_tab,if_pos hrl] at hr
    exact (congrArg (fun z => (project q M L z).1) hr).symm.trans
      (congrArg Prod.fst (LinearChargedMembersRAM.project_weave _ _ _ _ _ hq (hs.symm ▸ b.isLt) (hs.symm ▸ hrl)))
  · intro h
    have hrl := (LinearChargedDescriptorsRAM.project_bounds q M L x hq hx).2
    rw [hs] at hrl
    exact ⟨⟨_,hrl⟩,by rw [Tape.look_tab,if_pos hrl,←h]; exact LinearChargedMembersRAM.weave_project _ _ _ _ hq hx⟩

def normalization (L a f : ℕ) : ℂ := ((2:ℂ)^((L*a+2)*f))⁻¹
/-- Both membership tests address the member tape retained by the actual
charged cache. The cached scalar already contains the rectangle normalization. -/
def chargedValue (L a m f x y t : ℕ) (i : Fin (LinearChargedDescriptorsRAM.total (a+2) L t)) : ℂ :=
  let layer := ((run ChargedPlanBankRAM.compile ((L,a),m,f)).val.2).look t ChargedPlanBankRAM.CachedLayer.blank
  let M := (layer.2.look i.val ChargedPlanBankRAM.Piece.blank).1
  if occurs M x ∧ occurs M y then layer.1 else 0

theorem chargedValue_read {L a : ℕ} (ha : Even a) (m f x y t : ℕ) (ht : t<L/2+1)
    (i : Fin (LinearChargedDescriptorsRAM.total (a+2) L t)) :
    let M := LinearChargedDescriptorsRAM.members (a+2) L t i.val
    chargedValue L a m f x y t i =
      if occurs M x ∧ occurs M y then normalization L a f*LinearChargedCoefficientsRAM.coeff L t else 0 := by
  intro M
  unfold chargedValue
  rw [(ChargedPlanBankRAM.compile_ok L a m f ha).result]
  simp only [ChargedPlanBankRAM.family,Tape.look_tab,if_pos ht,if_pos i.isLt]
  rfl

theorem charged_members_injective (q L t : ℕ) (hq : 0<q)
    (i : Fin (LinearChargedDescriptorsRAM.total q L t)) :
    let M := LinearChargedDescriptorsRAM.members q L t i.val
    Function.Injective (fun u : Fin M.len => M.look u.val 0) := by
  intro M
  let j := i.val/q^t
  have hj : j<(SparseMiddleGradesRAM.grade L t).len := by
    rw [SparseMiddleGradesRAM.grade_len]
    apply (Nat.div_lt_iff_lt_mul (pow_pos hq _)).2
    exact i.isLt
  obtain ⟨D,hD,hsize,hmask⟩ := grade_mask hj
  let mask := LinearChargedDescriptorsRAM.maskAt q L t i.val
  have hf : LinearChargedMembersRAM.fixedCount mask L=t := by
    change LinearChargedMembersRAM.fixedCount ((SparseMiddleGradesRAM.grade L t).look j 0) L=t
    rw [←hmask,LinearChargedDescriptorsRAM.fixedCount_encode,inter_eq_left.mpr hD,hsize]
  have hread (u : Fin M.len) :
      M.look u.val 0=LinearChargedMembersRAM.weave q mask L (i.val%q^t) u.val := by
    unfold M LinearChargedDescriptorsRAM.members
    rw [Tape.look_tab,if_pos (show u.val<q^(L-t) from u.isLt)]
  intro u v he
  change M.look u.val 0=M.look v.val 0 at he
  have hu : u.val<q^(L-LinearChargedMembersRAM.fixedCount mask L) := by rw [hf]; exact u.isLt
  have hv : v.val<q^(L-LinearChargedMembersRAM.fixedCount mask L) := by rw [hf]; exact v.isLt
  apply Fin.ext
  rw [hread,hread] at he
  rcases lt_trichotomy u.val v.val with h|h|h
  · exact ((LinearChargedDescriptorsRAM.weave_strictMono q mask L _ hq hu hv h).ne he).elim
  · exact h
  · exact ((LinearChargedDescriptorsRAM.weave_strictMono q mask L _ hq hv hu h).ne he.symm).elim

theorem charged_layer {L a : ℕ} (ha : Even a) (m f x y t : ℕ) (ht : t<L/2+1) (hx : x<(a+2)^L) (hy : y<(a+2)^L) :
    let q := a+2
    (∑ i,chargedValue L a m f x y t i)=normalization L a f*
      (((((range L).powersetCard t).filter (fun D =>
        (project q (SparseMiddleGradesRAM.encode D) L x).1=(project q (SparseMiddleGradesRAM.encode D) L y).1)).card:ℂ)
        *LinearChargedCoefficientsRAM.coeff L t) := by
  intro q
  let W := normalization L a f*LinearChargedCoefficientsRAM.coeff L t
  let key (D : Finset ℕ) (z : ℕ) := (project q (SparseMiddleGradesRAM.encode D) L z).1
  let summand (p : ↥((range L).powersetCard t) × Fin (q^t)) : ℂ :=
    if key p.1.val x=p.2.val ∧ key p.1.val y=p.2.val then W else 0
  have he := Fintype.sum_equiv (paidAddress q L t) summand (chargedValue L a m f x y t) (by
    rintro ⟨D,b⟩
    unfold chargedValue
    rw [(ChargedPlanBankRAM.compile_ok L a m f ha).result]
    have hi : (paidAddress q L t (D,b)).val<LinearChargedDescriptorsRAM.total (a+2) L t := (paidAddress q L t (D,b)).isLt
    simp only [ChargedPlanBankRAM.family,Tape.look_tab,if_pos ht,if_pos hi]
    change summand (D,b)=if occurs (LinearChargedDescriptorsRAM.members q L t (paidAddress q L t (D,b)).val) x ∧
      occurs (LinearChargedDescriptorsRAM.members q L t (paidAddress q L t (D,b)).val) y then W else 0
    rw [member_key q L t x D b (by dsimp [q]; omega) hx,member_key q L t y D b (by dsimp [q]; omega) hy]
    dsimp only [summand,key]
    split_ifs <;> rfl)
  rw [←he,Fintype.sum_prod_type]
  have row (D : ↥((range L).powersetCard t)) :
      (∑ b : Fin (q^t),summand (D,b))=if key D.val x=key D.val y then W else 0 := by
    have hs := (support_size D.val (mem_powersetCard.mp D.property).1).trans (mem_powersetCard.mp D.property).2
    have hb := (LinearChargedDescriptorsRAM.project_bounds q (SparseMiddleGradesRAM.encode D.val) L x (by dsimp [q]; omega) hx).1
    rw [hs] at hb
    let b : Fin (q^t) := ⟨key D.val x,hb⟩
    rw [Finset.sum_eq_single b]
    · dsimp only [summand,b]
      by_cases e : key D.val x=key D.val y <;> simp [e,eq_comm]
    · intro c _ hc
      exact if_neg (fun ⟨h,_⟩ => hc (Fin.ext h.symm))
    · simp
  simp_rw [row]
  rw [Finset.sum_coe_sort ((range L).powersetCard t) (fun D => if key D x=key D y then W else 0)]
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  dsimp only [W,key]; ring

/-- Both summands are read from the actual numerical charged and free
plan banks. This is the normalized coefficient identity for a physical
source/destination label pair across the complete rectangle enumeration. -/
theorem bank_pencil {L a k : ℕ} (ha : Even a) (hq : a+2=2^(k+1)) (m f V x y : ℕ)
    (hx : x<(a+2)^L) (hy : y<(a+2)^L) :
    (∑ t ∈ range (L/2+1),∑ i,chargedValue L a m f x y t i)+
      (∑ p : Positions L k,physicalValue L a k m f V (normalization L a f) x y p)=
      if x=y then normalization L a f else 0 := by
  let N := normalization L a f
  let sumAt (t : ℕ) := (((((range L).powersetCard t).filter (fun D =>
    (project (a+2) (SparseMiddleGradesRAM.encode D) L x).1=(project (a+2) (SparseMiddleGradesRAM.encode D) L y).1)).card:ℂ)
    *LinearChargedCoefficientsRAM.coeff L t)
  have hp : (∑ t ∈ range (L/2+1),∑ i,chargedValue L a m f x y t i)=∑ t ∈ range (L/2+1),N*(sumAt t) :=
    Finset.sum_congr rfl (fun t ht => charged_layer ha m f x y t (mem_range.mp ht) hx hy)
  rw [hp,←Finset.mul_sum,physical_correction ha hq,←mul_add]
  have h := pencil L k x y (hq ▸ hx) (hq ▸ hy)
  rw [←hq] at h
  change (∑ t ∈ range (L/2+1),sumAt t)+correction L k x y=_ at h
  rw [h]; split <;> simp [N]


end
end AdaptiveDFT.LinearFreeCoverPencil


