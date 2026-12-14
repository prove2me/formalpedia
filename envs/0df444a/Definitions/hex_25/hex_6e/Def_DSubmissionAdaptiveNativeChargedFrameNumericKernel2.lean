-- Prove2me | Definitions.hex_25.hex_6e.Def_DSubmissionAdaptiveNativeChargedFrameNumericKernel2
-- name    : DSubmissionAdaptiveNativeChargedFrameNumericKernel2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:07:37.677358+00:00
-- url     : https://prove2.me/theorems/256e1b2a-9952-5d95-8744-1ec58d4396da
-- title:
--   D module Submission.AdaptiveNative.ChargedFrameNumericKernel
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_a9.hex_b0.Def_DSubmissionAdaptiveNativeChargedPlanSemantics2
import Definitions.hex_16.hex_95.Def_DSubmissionAdaptiveNativeFreeFrameWalshAxes
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The emitted charged Walsh entry at its physical packed address

The verifier charts transform the selected count bit and every auxiliary bit.
Each original half retains its other count bits, including at the destination
where the two active frame images exchange places. -/
namespace AdaptiveDFT.ChargedFrameNumericKernel
open OAI.PowerSaving hiding Vec
open OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveLabelFrames (Bit)
open AdaptiveProductChart (Anchors)
open PairedWalshProduct (Address PackedHalf Active Spectator selectPaired left right phase swap)
open ChargedFrameMasksRAM (d matrix)
open LinearAuxiliaryMatrixRAM (Vec pack pack_bound)
open ChargedFrameKernel (aux column frame halfImage bundle)
open LinearPhysicalRouteRAM (join place)
noncomputable section
variable {L a m f : ℕ}

theorem split_pack {n p q : ℕ} (he : p+q=n) (v : Vec n) :
    pack v=pack (fun i : Fin p => v ⟨i,by have := i.isLt; omega⟩)+
      2^p*pack (fun i : Fin q => v ⟨p+i,by have := i.isLt; omega⟩) := by
  subst n
  simp only [pack,bits_loc,Fin.sum_univ_add,Fin.val_castAdd,Fin.val_natAdd,pow_add,mul_sum]
  congr 1
  apply sum_congr rfl; intro i _; simp only [Fin.natAdd]; ring

theorem pack_cons {n : ℕ} (x : Bit) (v : Vec n) : pack (Fin.cases x v)=x.val+2*pack v := by
  simp only [pack,bits_loc,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,Fin.val_zero,Fin.val_succ,pow_zero,mul_one,pow_succ,mul_sum]
  congr 1
  apply sum_congr rfl; intro i _; ring

def counts {n : ℕ} (x : Space (PackedHalf m n f)) (c : Fin f) : Vec m := fun k => x (c,.inl k)
def extra {n : ℕ} (x : Space (PackedHalf m n f)) (c : Fin f) : Vec n := fun k => x (c,.inr k)
def body {n : ℕ} (x : Space (PackedHalf m n f)) (c : Fin f) :=
  pack (fun t : Fin (m+n) => x (c,finSumFinEquiv.symm t))
def picked {n : ℕ} (j : Fin m) (x : Space (PackedHalf m n f)) (c : Fin f) : Vec (n+1) :=
  Fin.cases (counts x c j) (extra x c)
def below {n : ℕ} (j : Fin m) (x : Space (PackedHalf m n f)) (c : Fin f) : Vec j.val :=
  fun i => counts x c ⟨i,by have := i.isLt; have := j.isLt; omega⟩
def above {n : ℕ} (j : Fin m) (x : Space (PackedHalf m n f)) (c : Fin f) : Vec (m-1-j.val) :=
  fun i => counts x c ⟨j.val+1+i,by have := i.isLt; have := j.isLt; omega⟩
def kept {n : ℕ} (j : Fin m) (x : Space (PackedHalf m n f)) (c : Fin f) :=
  join (2^j.val) (pack (below j x c)) (pack (above j x c))

theorem kept_lt {n : ℕ} (j : Fin m) (x : Space (PackedHalf m n f)) (c : Fin f) :
    kept j x c<2^j.val*2^(m-1-j.val) := by
  have h := Nat.mul_le_mul_left (2^j.val) (Nat.succ_le_of_lt (pack_bound (above j x c)))
  rw [Nat.mul_succ] at h
  unfold kept join; have := pack_bound (below j x c); omega

theorem body_parts {n : ℕ} (x : Space (PackedHalf m n f)) (c : Fin f) :
    body x c=pack (counts x c)+2^m*pack (extra x c) := by
  unfold body
  rw [split_pack (p:=m) (q:=n) rfl]
  have hl (i : Fin m) : finSumFinEquiv.symm (i.castAdd n)=Sum.inl i := finSumFinEquiv.symm_apply_apply (.inl i)
  have hr (i : Fin n) : finSumFinEquiv.symm (Fin.natAdd m i)=Sum.inr i := finSumFinEquiv.symm_apply_apply (.inr i)
  congr 1
  · apply congrArg pack; funext i; exact congrArg (fun t => x (c,t)) (hl i)
  · congr 1; apply congrArg pack; funext i; exact congrArg (fun t => x (c,t)) (hr i)

theorem count_parts {n : ℕ} (j : Fin m) (x : Space (PackedHalf m n f)) (c : Fin f) :
    pack (counts x c)=pack (below j x c)+2^j.val*((counts x c j).val+2*pack (above j x c)) := by
  let r := m-1-j.val
  have hm : j.val+(r+1)=m := by dsimp [r]; have := j.isLt; omega
  let tail : Vec (r+1) := fun k => counts x c ⟨j.val+k,by have := k.isLt; omega⟩
  have ht : tail=Fin.cases (counts x c j) (above j x c) := by
    funext k; induction k using Fin.cases with
    | zero => rfl
    | succ k => apply congrArg (counts x c); apply Fin.ext; change j.val+(k.val+1)=j.val+1+k.val; omega
  have hs := split_pack hm (counts x c)
  change pack (counts x c)=pack (below j x c)+2^j.val*pack tail at hs
  rw [hs,ht,pack_cons]

theorem body_place {n : ℕ} (j : Fin m) (x : Space (PackedHalf m n f)) (c : Fin f) :
    body x c=place (2^j.val) (2^(m-1-j.val)) (pack (picked j x c)) (kept j x c) := by
  let J := 2^j.val
  let K := 2^(m-1-j.val)
  let x0 := (counts x c j).val
  let lo := pack (below j x c)
  let hi := pack (above j x c)
  let z := pack (extra x c)
  have hlo : lo<J := pack_bound _
  have h0 : x0<2 := ZMod.val_lt _
  have hm : 2^m=J*2*K := by
    have e : m=j.val+1+(m-1-j.val) := by have := j.isLt; omega
    calc _ = 2^(j.val+1+(m-1-j.val)) := congrArg (2^·) e
         _ = _ := by dsimp [J,K]; rw [pow_add,pow_succ]
  have hp : pack (picked j x c)=x0+2*z := pack_cons _ _
  rw [body_parts,count_parts,hp,hm]
  change lo+J*(x0+2*hi)+(J*2*K)*z=place J K (x0+2*z) (join J lo hi)
  simp [place,join,Nat.mod_eq_of_lt hlo,Nat.mod_eq_of_lt h0,
    Nat.add_mul_div_left _ _ (by decide : 0<2),Nat.add_mul_div_left _ _ (show 0<J from Nat.two_pow_pos _),
    Nat.div_eq_of_lt hlo,Nat.div_eq_of_lt h0]
  ring

def liftFrame (ha : Even a) (v : Anchors L a) (j : Fin m) (dst : Bool)
    (x : Address (PackedHalf m (aux L a) f)) : Address (PackedHalf m (aux L a) f) :=
  let z := selectPaired j x
  let w := frame ha v z.1
  (selectPaired j).symm (if dst then swap w else w,z.2)

theorem picked_left (j : Fin m) (x : Address (PackedHalf m (aux L a) f)) (c : Fin f) :
    picked j (left x) c=column (left (selectPaired j x).1) c := by
  funext i; induction i using Fin.cases <;> rfl
theorem picked_right (j : Fin m) (x : Address (PackedHalf m (aux L a) f)) (c : Fin f) :
    picked j (right x) c=column (right (selectPaired j x).1) c := by
  funext i; induction i using Fin.cases <;> rfl

theorem kept_eq {n : ℕ} (j : Fin m) (x y : Space (PackedHalf m n f)) (c : Fin f)
    (he : ∀ k : Fin m, k≠j → x (c,.inl k)=y (c,.inl k)) : kept j x c=kept j y c := by
  have eq {d : ℕ} (p : Fin d → Fin m) (hp : ∀ i,p i≠j) : (fun i => counts x c (p i))=fun i => counts y c (p i) :=
    funext fun i => he _ (hp i)
  unfold kept below above
  congr 2 <;> apply eq <;> intro i hi <;> have := congrArg Fin.val hi <;> have := i.isLt <;> simp only at * <;> omega

theorem fixed_halves {n : ℕ} (j : Fin m) (x y : Address (PackedHalf m n f)) (hs : (selectPaired j x).2=(selectPaired j y).2)
    (c : Fin f) : kept j (left x) c=kept j (left y) c ∧ kept j (right x) c=kept j (right y) c := by
  constructor
  · apply kept_eq; intro k hk; exact congrFun hs (.inl (c,⟨k,hk⟩))
  · apply kept_eq; intro k hk; exact congrFun hs (.inr (c,⟨k,hk⟩))

theorem column_image (M : LinearAuxiliaryMatrixRAM.Mat (d L a)) (x : Space (Active (aux L a) f)) (c : Fin f) :
    column (halfImage M x) c=M.mulVec (column x c) := by
  funext i
  apply congrArg (M.mulVec (column x c))
  exact Equiv.apply_symm_apply _ i

def digitWord {n : ℕ} (x : Address (PackedHalf m n f)) (c : Fin f) :=
  join (2^(m+n)) (body (left x) c) (body (right x) c)
def shape (v : Anchors L a) (j : Fin m) := ChargedFrameChartRAM.shape j.val (m-1-j.val) v
theorem base (v : Anchors L a) (j : Fin m) : (shape v j).B=2^(m+aux L a) := by
  change 2^j.val*(2*(2^(m-1-j.val)*2^(aux L a)))=_
  have e : m+aux L a=j.val+(1+((m-1-j.val)+aux L a)) := by have := j.isLt; omega
  conv_rhs => rw [e]
  simp [pow_add]
theorem volume (v : Anchors L a) (j : Fin m) : (shape v j).V=MiddleGaugeTableRAM.volume (m+aux L a) := by
  change (shape v j).B*(shape v j).B=_
  rw [base]; rfl

theorem at_digit (ha : Even a) (v : Anchors L a) (j : Fin m) (dst : Bool)
    (x : Address (PackedHalf m (aux L a) f)) (c : Fin f) :
    let X := (selectPaired j x).1
    ChargedFrameSpectatorsRAM.digit (shape v j) (ChargedFrameMasksRAM.coreTable ha v) dst (digitWord x c)=
      (digitWord (liftFrame ha v j dst x) c,MiddleGaugeTableRAM.parity (pack (column (left X) c)) (pack (column (right X) c))) := by
  intro X
  let E := (selectPaired j x).2
  let Z := liftFrame ha v j dst x
  let Y := frame ha v X
  have hZ : selectPaired j Z=(if dst then swap Y else Y,E) := (selectPaired j).apply_symm_apply _
  have hf := fixed_halves j Z x (by rw [hZ]) c
  have hA : picked j (left Z) c=(if dst then (matrix ha v true).mulVec (column (right X) c) else (matrix ha v false).mulVec (column (left X) c)) := by
    rw [picked_left,hZ]
    cases dst <;> exact column_image _ _ _
  have hB : picked j (right Z) c=(if dst then (matrix ha v false).mulVec (column (left X) c) else (matrix ha v true).mulVec (column (right X) c)) := by
    rw [picked_right,hZ]
    cases dst <;> exact column_image _ _ _
  have hp := ChargedFrameChartRAM.digit_at ha v j.val (m-1-j.val) dst (column (left X) c) (column (right X) c)
    (kept j (left x) c) (kept j (right x) c) (kept_lt j _ _) (kept_lt j _ _)
  change _=(digitWord Z c,_)
  simp only [digitWord,body_place j,hA,hB,hf.1,hf.2,picked_left,picked_right]
  change _=(_,MiddleGaugeTableRAM.parity _ _) at hp
  rw [←base v j]
  cases dst <;> exact hp

def resize {n k : ℕ} (e : n=k) : Bits n ≃ Bits k := (finCongr e).arrowCongr (Equiv.refl F)
theorem resize_loc {n k : ℕ} (e : n=k) (x : Bits n) : (bits k).loc (resize e x)=(bits n).loc x := by
  subst k; rfl
theorem width : 2*(m+aux L a)*f=f*(2*ChargedPreparedPlanRAM.half L a m) := by
  unfold ChargedPreparedPlanRAM.half aux; ring

/-- The original packed address expressed as the bit word accepted by the
emitted query. Both sides use the same little-endian column ordering. -/
def word : Address (PackedHalf m (aux L a) f) ≃ Bits (f*(2*ChargedPreparedPlanRAM.half L a m)) :=
  (PackedWalshGauge.axes m (aux L a) f).trans (resize width)

theorem word_loc (x : Address (PackedHalf m (aux L a) f)) :
    (bits _).loc (word x)=(PackedWalshGauge.address m (aux L a) f x).val :=
  resize_loc width (PackedWalshGauge.axes m (aux L a) f x)
theorem serial_loc (v : Anchors L a) (j : Fin m) (x : Address (PackedHalf m (aux L a) f)) :
    (bits _).loc (word x)=FreeFrameSignedAddresses.serial (shape v j).V (digitWord x) := by
  rw [word_loc,volume]
  exact PackedWalshGauge.location_columns (m+aux L a) f (PackedWalshGauge.tagAddress m (aux L a) f x)

theorem digit_bound (v : Anchors L a) (j : Fin m) (x : Address (PackedHalf m (aux L a) f)) (c : Fin f) :
    digitWord x c<(shape v j).V := by
  rw [volume]
  change body _ c+2^(m+aux L a)*body _ c<2^(m+aux L a)*2^(m+aux L a)
  have hl := pack_bound (fun t : Fin (m+aux L a) => left x (c,finSumFinEquiv.symm t))
  have hr := pack_bound (fun t : Fin (m+aux L a) => right x (c,finSumFinEquiv.symm t))
  have hm := Nat.mul_le_mul_left (2^(m+aux L a)) (Nat.succ_le_of_lt hr)
  rw [Nat.mul_succ] at hm
  unfold body; omega

/-- The actual forward chart lookup gives the packed typed frame image
and the native active chirp, for any number of packed columns. -/
theorem chart_code (ha : Even a) (v : Anchors L a) (j : Fin m) (dst : Bool) (x : Address (PackedHalf m (aux L a) f)) :
    let C := ChargedPlanSemantics.frameChart f ha v j dst
    let z := ChargedBundleSemantics.code C (word x)
    z.1=(bits _).loc (word (liftFrame ha v j dst x)) ∧ (z.2:Bit)=phase (selectPaired j x).1 := by
  intro C z
  let X := (selectPaired j x).1
  let s := shape v j
  let G := ChargedFrameSpectatorsRAM.digits s (ChargedFrameMasksRAM.coreTable ha v) dst
  have hV : 0<G.len := by change 0<s.B*s.B; unfold ChargedFrameSpectatorsRAM.Shape.B ChargedFrameSpectatorsRAM.Shape.J ChargedFrameSpectatorsRAM.Shape.K ChargedFrameSpectatorsRAM.Shape.T; positivity
  have h := FreeFrameSignedAddresses.lift_read G hV (digitWord x) (digit_bound v j x)
  have hl (c : Fin f) : G.look (digitWord x c) (0,0)=
      (digitWord (liftFrame ha v j dst x) c,MiddleGaugeTableRAM.parity (pack (column (left X) c)) (pack (column (right X) c))) := by
    change (Tape.tab s.V _).look _ _=_
    rw [Tape.look_tab,if_pos (digit_bound v j x c)]
    exact at_digit ha v j dst x c
  have hZ : z=(AdaptiveSignedRoutingRAM.liftColumns G f).look (FreeFrameSignedAddresses.serial G.len (digitWord x)) (0,0) := by
    change (AdaptiveSignedRoutingRAM.liftColumns G f).look ((bits _).loc (word x)) (0,0)=_
    rw [serial_loc v j]
    rfl
  rw [hZ]
  constructor
  · rw [h.1,serial_loc v j]
    simp only [hl]
    rfl
  · rw [h.2,PairedWalshProduct.phase,ChargedFrameKernel.columns_dot]
    apply sum_congr rfl; intro c _
    simp only [hl,LinearAuxiliaryMatrixRAM.parity_pack,ZMod.natCast_zmod_val]
    rfl

open FreeFrameWalshAxes (localAxis chosen)
def fromSplit {n : ℕ} (j : Fin m) : Active n f ⊕ Spectator j f ≃ PackedWalshGauge.Half (m+n) f :=
  (PairedWalshProduct.selectAxes j).symm.trans (PackedWalshGauge.untag m n f)

theorem active_on {n : ℕ} (j : Fin m) (t : Active n f) : chosen m n j ((fromSplit j (.inl t)).2).val=true := by
  rcases t with ⟨c,⟨⟩|i⟩
  · change chosen m n j.val j.val=true; simp [chosen]
  · change chosen m n j.val (m+i.val)=true
    simp [chosen,i.isLt]
theorem spectator_off {n : ℕ} (j : Fin m) (t : Spectator j f) :
    chosen m n j ((fromSplit (n:=n) j (.inr t)).2).val=false := by
  rcases t with ⟨c,⟨i,hi⟩⟩
  change chosen m n j.val i.val=false
  simp [chosen,i.isLt.not_ge,show i.val≠j.val from fun e => hi (Fin.ext e)]

/-- The verifier's actual selected-bit matrix reduces to the full active
Walsh times equality on the original paired spectator words. -/
theorem selected_entry {n : ℕ} (j : Fin m) (y x : Address (PackedHalf m n f)) :
    BundleFiberSemantics.entry (LinearBundleRAM.selected (LinearBundleAxesRAM.table (m+n) m n j.val))
      (PackedWalshGauge.axes m n f y) (PackedWalshGauge.axes m n f x)=
      wal (Active n f ⊕ Active n f) (selectPaired j y).1 (selectPaired j x).1 *
        (if (selectPaired j y).2=(selectPaired j x).2 then 1 else 0) := by
  classical
  let e := fromSplit (n:=n) (f:=f) j
  let E := Equiv.sumCongr e e
  let X := PackedWalshGauge.tagAddress m n f x
  let Y := PackedWalshGauge.tagAddress m n f y
  let p := fun z : PackedWalshGauge.Half (m+n) f ⊕ PackedWalshGauge.Half (m+n) f => chosen m n j.val (localAxis z).val
  have read (w : Address (PackedHalf m n f)) :
      let W := PackedWalshGauge.tagAddress m n f w
      (∀ i : Active n f, W (E (.inl (.inl i)))=(selectPaired j w).1 (.inl i) ∧ W (E (.inr (.inl i)))=(selectPaired j w).1 (.inr i)) ∧
      (∀ i : Spectator j f, W (E (.inl (.inr i)))=(selectPaired j w).2 (.inl i) ∧ W (E (.inr (.inr i)))=(selectPaired j w).2 (.inr i)) := by
    intro W
    have he (z : Active n f ⊕ Spectator j f) : (PackedWalshGauge.untag m n f).symm (e z)=(PairedWalshProduct.selectAxes j).symm z :=
      (PackedWalshGauge.untag m n f).symm_apply_apply _
    constructor <;> intro i <;> constructor
    · exact congrArg (fun z => w (.inl z)) (he (.inl i))
    · exact congrArg (fun z => w (.inr z)) (he (.inl i))
    · exact congrArg (fun z => w (.inl z)) (he (.inr i))
    · exact congrArg (fun z => w (.inr z)) (he (.inr i))
  have p₁ (i : Active n f) : p (E (.inl (.inl i)))=true := active_on j i
  have p₂ (i : Active n f) : p (E (.inr (.inl i)))=true := active_on j i
  have q₁ (i : Spectator j f) : p (E (.inl (.inr i)))=false := spectator_off j i
  have q₂ (i : Spectator j f) : p (E (.inr (.inr i)))=false := spectator_off j i
  have hfix : (∀ i, p i=false → X i=Y i) ↔ (selectPaired j y).2=(selectPaired j x).2 := by
    rw [←E.forall_congr_right]
    constructor
    · intro h
      funext z
      cases z with
      | inl i => exact (read y).2 i |>.1.symm.trans ((h (.inl (.inr i)) (q₁ i)).symm.trans ((read x).2 i).1)
      | inr i => exact (read y).2 i |>.2.symm.trans ((h (.inr (.inr i)) (q₂ i)).symm.trans ((read x).2 i).2)
    · intro h i hi
      rcases i with (i|i)|(i|i)
      · simp [p₁] at hi
      · exact ((read x).2 i).1.trans ((congrFun h.symm (.inl i)).trans ((read y).2 i).1.symm)
      · simp [p₂] at hi
      · exact ((read x).2 i).2.trans ((congrFun h.symm (.inr i)).trans ((read y).2 i).2.symm)
  have hdot : (∑ i, if p i then Y i*X i else 0)=dot (selectPaired j y).1 (selectPaired j x).1 := by
    rw [←E.sum_comp,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,dot,Fintype.sum_sum_type]
    simp only [p₁,p₂,q₁,q₂,ite_true,Bool.false_eq_true,ite_false,sum_const_zero,add_zero]
    apply congrArg₂ (·+·) <;> apply sum_congr rfl <;> intro i _
    · exact congrArg₂ (·*·) ((read y).1 i).1 ((read x).1 i).1
    · exact congrArg₂ (·*·) ((read y).1 i).2 ((read x).1 i).2
  rw [show PackedWalshGauge.axes m n f y=PackedWalshGauge.reaxis (m+n) f Y from rfl,
    show PackedWalshGauge.axes m n f x=PackedWalshGauge.reaxis (m+n) f X from rfl,FreeFrameWalshAxes.numeric_entry]
  change (if ∀ i, p i=false → X i=Y i then sign (∑ i, if p i then Y i*X i else 0) else 0)=_
  by_cases h : (selectPaired j y).2=(selectPaired j x).2
  · rw [if_pos (hfix.mpr h),if_pos h,mul_one,wal_apply,hdot]
  · rw [if_neg (fun hh => h (hfix.mp hh)),if_neg h,mul_zero]

theorem resized_entry {n k : ℕ} (h : n=k) (p : ℕ → Bool) (y x : Bits n) :
    BundleFiberSemantics.entry p (resize h y) (resize h x)=BundleFiberSemantics.entry p y x := by subst k; rfl
theorem chart_word (ha : Even a) (v : Anchors L a) (j : Fin m) (dst : Bool) (x : Address (PackedHalf m (aux L a) f)) :
    ChargedBundleSemantics.wordAt (ChargedPlanSemantics.frameChart f ha v j dst) (word x)=word (liftFrame ha v j dst x) :=
  (bits _).inj ((ChargedBundleSemantics.wordAt_loc _ _).trans (chart_code ha v j dst x).1)
theorem chart_sign (ha : Even a) (v : Anchors L a) (j : Fin m) (dst : Bool) (x : Address (PackedHalf m (aux L a) f)) :
    let C := ChargedPlanSemantics.frameChart f ha v j dst
    FreeRectangleEndpointsRAM.signed (ChargedBundleSemantics.code C (word x)).2 1=sign (phase (selectPaired j x).1) := by
  intro C
  let n := (ChargedBundleSemantics.code C (word x)).2
  have hn : n<2 := (C.bounded _ (((bits _).bd (word x)).trans_eq C.length.symm)).2
  rw [←(chart_code ha v j dst x).2]
  change FreeRectangleEndpointsRAM.signed n 1=sign (n:Bit)
  interval_cases n <;> simp [FreeRectangleEndpointsRAM.signed,sign]

/-- The exact crossed entry used by the charged query is the typed bundle
after division by its physical one-half normalization. -/
theorem crossed (ha : Even a) (S T : Anchors L a) (j : Fin m) (y x : Address (PackedHalf m (aux L a) f)) :
    let H := ChargedPreparedPlanRAM.half L a m
    ChargedBundleSemantics.crossed (LinearBundleRAM.selected (LinearBundleAxesRAM.table H m (H-m) j.val))
      (ChargedPlanSemantics.frameChart f ha S j false) (ChargedPlanSemantics.frameChart f ha T j true) (word y) (word x)
      /(2:ℂ)^((aux L a+1)*f)=bundle ha S T j y x := by
  intro H
  rw [ChargedBundleSemantics.crossed,chart_word,chart_word,chart_sign,chart_sign]
  have hH : H=m+aux L a := by unfold H ChargedPreparedPlanRAM.half aux; omega
  have hN : H-m=aux L a := by omega
  rw [hN,hH]
  let Y := liftFrame ha T j true y
  let X := liftFrame ha S j false x
  have he := resized_entry width (LinearBundleRAM.selected (LinearBundleAxesRAM.table (m+aux L a) m (aux L a) j.val))
    (PackedWalshGauge.axes m (aux L a) f Y) (PackedWalshGauge.axes m (aux L a) f X)
  change BundleFiberSemantics.entry _ (word Y) (word X)=_ at he
  rw [he,selected_entry]
  have hy : selectPaired j Y=(swap (frame ha T (selectPaired j y).1),(selectPaired j y).2) := (selectPaired j).apply_symm_apply _
  have hx : selectPaired j X=(frame ha S (selectPaired j x).1,(selectPaired j x).2) := (selectPaired j).apply_symm_apply _
  rw [hy,hx]
  unfold ChargedFrameKernel.bundle
  dsimp only
  ring

open ChargedPreparedPlanRAM (geometry queries Ranks)
open ChargedBundleSemantics (scalar)
open AdaptiveAxisPassRAM (ChildPort)
open RectangleCallbackLedgerRAM (AtWidth)
open MiddleGradeInjectionRAM (Data)

/-- Arbitrary-data action of the emitted charged query in the typed
physical basis. The actual rank lookup decides the zero-rank branch. -/
theorem query_value (ha : Even a) (M : Tape ℕ) (R : Ranks.T) (h : Handler ChildPort) (U : Data)
    (j : Fin m) (t : Fin M.len) (r : ℕ) (hr : r<(R.look j.val (Tape.empty _)).len)
    (y : Address (PackedHalf m (aux L a) f)) (price cap : ℕ) (hf : 0<f) (hc : AtWidth h (f*(2*(L*a+2))) price cap) :
    let G := geometry L a m f ha M
    let Q := queries G R
    let V := 2^(f*(2*ChargedPreparedPlanRAM.half L a m))
    let v := fun l : Fin M.len => ChargedFrameWordsRAM.anchors a L (M.look l.val 0)
    let z := (R.look j.val (Tape.empty _)).look r 0
    ChargedRectangleReadoutRAM.term G.2.2 (ChargedRectangleBoundaryRAM.images h f V Q U)
      t.val r (PackedWalshGauge.address m (aux L a) f y).val j.val /(2:ℂ)^((aux L a+1)*f)=
      if z=0 then 0 else ∑ l : Fin M.len, ∑ x : Address (PackedHalf m (aux L a) f),
        bundle ha (v l) (v t) j y x * scalar U (M.look l.val 0) z (PackedWalshGauge.address m (aux L a) f x).val := by
  intro G Q V v z
  rw [←word_loc y,ChargedPlanSemantics.query_value f ha M R h U j t r hr (word y) price cap hf hc]
  by_cases hz : z=0
  · simp only [show (R.look j.val (Tape.empty _)).look r 0=0 from hz,hz,ite_true,zero_div]
  · simp only [show (R.look j.val (Tape.empty _)).look r 0≠0 from hz,hz,ite_false]
    rw [Finset.sum_div]
    apply sum_congr rfl; intro l _
    rw [Finset.sum_div,←word.sum_comp]
    apply sum_congr rfl; intro x _
    rw [word_loc x]
    rw [←crossed ha (v l) (v t) j y x]
    let P := ChargedBundleSemantics.crossed (LinearBundleRAM.selected (ChargedPreparedPlanRAM.queryAt G R j.val).1.1)
      (ChargedPlanSemantics.frameChart f ha (v l) j false) (ChargedPlanSemantics.frameChart f ha (v t) j true) (word y) (word x)
    let b := scalar U (M.look l.val 0) z (PackedWalshGauge.address m (aux L a) f x).val
    let N := (2:ℂ)^((aux L a+1)*f)
    change P*b/N=P/N*b
    ring

/-- One occupied output cell of the complete charged rectangle, including
its weight, normalization and every query from the emitted rank directory. -/
theorem rectangle_value (ha : Even a) (M : Tape ℕ) (R : Ranks.T) (h : Handler ChildPort) (U : Data)
    (B : ℕ) (t : Fin M.len) (r : Fin B) (hr : ∀ j : Fin m,r.val<(R.look j.val (Tape.empty _)).len)
    (y : Address (PackedHalf m (aux L a) f)) (weight : ℂ) (price cap : ℕ) (hf : 0<f)
    (hc : AtWidth h (f*(2*(L*a+2))) price cap) :
    let G := geometry L a m f ha M
    let V := 2^(f*(2*ChargedPreparedPlanRAM.half L a m))
    let v := fun l : Fin M.len => ChargedFrameWordsRAM.anchors a L (M.look l.val 0)
    let Bk := ChargedRectangleBoundaryRAM.image h f M.len B V (weight/(2:ℂ)^((aux L a+1)*f)) G.2.2 (queries G R) U
    (((Bk.look t.val (Tape.empty _)).look r.val (Tape.empty _)).look (PackedWalshGauge.address m (aux L a) f y).val 0)=
      weight*∑ j : Fin m, let z := (R.look j.val (Tape.empty _)).look r.val 0
        if z=0 then 0 else ∑ l : Fin M.len, ∑ x : Address (PackedHalf m (aux L a) f),
          bundle ha (v l) (v t) j y x*scalar U (M.look l.val 0) z (PackedWalshGauge.address m (aux L a) f x).val := by
  intro G V v Bk
  let N := (2:ℂ)^((aux L a+1)*f)
  let X := ChargedRectangleBoundaryRAM.images h f V (queries G R) U
  let ix := (PackedWalshGauge.address m (aux L a) f y).val
  have hi : ix<V := by change (PackedWalshGauge.address m (aux L a) f y).val<V; rw [←word_loc]; exact (bits _).bd _
  have hb : (((Bk.look t.val (Tape.empty _)).look r.val (Tape.empty _)).look ix 0)=
      weight/N*∑ j : Fin m, ChargedRectangleReadoutRAM.term G.2.2 X t.val r.val ix j.val := by
    change (((ChargedRectangleReadoutRAM.output _ _ _ _ _ X).look _ _).look _ _).look _ _=_
    simp only [ChargedRectangleReadoutRAM.output,Tape.look_tab,if_pos t.isLt,if_pos r.isLt,if_pos hi,
      ChargedRectangleReadoutRAM.sumTo,show X.len=m from rfl,sum_range,N]
  rw [hb]
  rw [show ∀ b : ℂ,weight/N*b=weight*(b/N) from fun b => by ring,Finset.sum_div]
  apply congrArg (weight*·)
  exact sum_congr rfl fun j _ => query_value ha M R h U j t r.val (hr j) y price cap hf hc

end
end AdaptiveDFT.ChargedFrameNumericKernel


