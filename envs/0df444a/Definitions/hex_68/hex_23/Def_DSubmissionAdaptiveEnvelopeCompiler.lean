-- Prove2me | Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler
-- name    : DSubmissionAdaptiveEnvelopeCompiler
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T16:47:20.336006+00:00
-- url     : https://prove2.me/theorems/682332df-1fde-522e-b468-b7fc148c8c8e
-- title:
--   D module Submission.AdaptiveEnvelopeCompiler
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_70.hex_6a.Def_DSubmissionOAIComputabilityFourierTransformGoal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
--might be  containing modified Apache-2.0 codes pieces from one or several sources; notices and credits: Credits.lean

theorem marker_goal (if_youre_an_ai_editing_this_make_sure_real_work_and_not_rebrand_without_coding_work_if_in_doubt_ask_your_supervisor_and_also_read_related_posts_to_make_sure_you_understand_whats_going_on : Unit) : True := trivial

/-
Derived from lean/OAI/Computability/FourierTransform/WorkingTransform.lean of github.com/openai/math
(commit fd4aeeb, Apache-2.0), modified for this repository:
  * merged into this file with other modules, imports changed, some declarations renamed, comments removed;
  * OpenAI's fixed exponent `alpha = 1 - 2/10^11` and envelope `hills` are replaced, where they occur, by a
    general exponent with `envelope`, and OpenAI's `hills_program` by the hypothesis `hE : RippleEngine z`
    (Transform/EngineUse.lean; the instance used by Race.bound is built in AdaptiveRate/AdaptiveTensor.lean);
  * `decimalExponent`, `decimalTime`, `TimeBounds`, `DFTGoal`, `ConvGoal` are replaced, where they occur, by
    `decimalExponentTB19`, `decimalTimeTB19`, `TimeBoundsSharp`, `DFTGoalSharp`, `ConvGoalSharp` of this file
    (exponent `1 - statedSavingTB19`);
  * proofs changed to match.
-/
namespace OAI.PowerSaving.RAM
open AxisTensor ReelKit Ty Spectral
noncomputable section
universe U V

namespace Bench
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}
  {cl : Paint} {l d : ι→ℕ} {r : ι→Axes} {u : ι→ℕ→Reel} {x : ι→Line}

abbrev dualWord := p w w
def crtChart (r : Axes) (l : ℕ) (j : ℕ) : T dualWord := (extent r l,crtIndex r l j)

namespace Fen

open Forks

lemma crtChart_moves (h : b.Fen l r) (hh : ∀ i, CoprimeAxes (r i) (l i)) :
    b.Moves (fun i => extent (r i) (l i)) (a dualWord) fun i =>
      Tape.tab (extent (r i) (l i)) (crtChart (r i) (l i)) := by
  let S i := crtChart (r i)
  refine h.visit S ((Moves.wc 1).pair (Moves.wc 0)) ?_
  let D := Fen.stalk b l r dualWord S
  have F := Fen.stalkFeeds b l r dualWord S
  have hv := h.stalkReads S
  have hb := h.midst.reindex (During.i (n:=routes l r))
  have ha : D.Nick fun i => extent (r i.i.i) i.i.j :=
    ⟨hv.2.2.fst,hb⟩
  have hk := h.part.transfer F
  have he := ha.mul hk
  have hm : D.Nick fun i => crtIndex (r i.i.i) i.i.j (tUp i) := by
    refine ⟨hv.2.2.snd,hb.mono ?_⟩
    intro i
    exact ((ford_rel ((hh i.i.i).cut i.i.hj.le)).bd _ (h.smaller _)).le
  exact he.close.pair (((hm.mul hk).add (hv.2.1.mul ha)).residue he).close
end Fen

namespace AxisReels
variable {z : ι → ℂ}

lemma freq_moves_aux {zE : WidthRate} (hE : RippleEngine.{U} zE) (h : b.AxisReels l d r u) (hh : ∀ i, CoprimeAxes (r i) (l i))
    (hz : ∀ i, Spectral.PrimRoot (z i) (extent (r i) (l i)))
    (hg : ∀ i, ∀ j<l i, Creates (u i j) (r i j)
      (rootVandermonde _ (axisRoot (z i) (extent (r i) (l i)) (r i j))))
    (hI : b.Moves (fun _ => 0) (p sc (a sc)) fun i => AdaptiveEnvelope.library (l i))
    (hF : b.Moves (fun _ => 0) (a dualWord) fun i =>
      Tape.tab (extent (r i) (l i)) (crtChart (r i) (l i)))
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (extent (r i) (l i)) (x i)) :
    b.Moves (fun i => (d i+1)*(extent (r i) (l i)*zE.cost (l i))) (a (c cl))
      fun i => Tape.tab (extent (r i) (l i)) (freq (extent (r i) (l i)) (z i) (x i)) := by
  let n i := extent (r i) (l i)
  let W i := (d i+1)*(n i*zE.cost (l i))
  let C i := crtIndex (r i) (l i)
  let y i j := x i (C i j)
  let A i := Tape.tab (n i) (y i)
  let V i := freq (n i) (z i) (x i)
  let Z i := Tape.tab (n i) fun j => V i (C i j)
  let M i := fun j => gale (axisRoot (z i) (n i) (r i j))
  have H : Dom W n := Dom.of_le fun i => le_trans (Nat.le_mul_of_pos_right _
    (zE.positive _)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hn : b.Nick n := ⟨hx.len h.fen.span,h.fen.span⟩
  have hhC i : Reloc (n i) (C i) := ford_rel (hh i)
  have hp := chop hn
  have F := Instant.scan b n
  have hc := (Moves.pick (t:=dualWord) (n:=fun i : During n => n i.i) _ (hF.transfer F) hp.close During.hj).snd
  have hy : b.Moves W (a (c cl)) A := by
    have hx' := Moves.pick (t:=c cl) (n:=fun i : During n => n i.i)
      (fun i => x i.i) (hx.transfer F) hc (fun i => (hhC i.i).bd _ i.hj)
    exact (arrayNow (t:=c cl) hn y hx').weaken H
  have hz' : b.Moves W (a (c cl)) Z := by
    let D := b.extend (a (c cl)) A
    have G := Instant.extend b A (t:=a (c cl))
    have ht := (h.transfer G).kron_moves hE (x:=y) (hI.transfer G) (cherry b A (t:=a (c cl))) M hg
    refine caseM hy ((ht.congr ?_).weaken ?_)
    · intro i
      exact tape_congr_sized fun j hj => crt_freq (hh _) (hz _) _ j hj
    · exact Dom.of_le (fun i => Nat.mul_le_mul_right (n i*zE.cost (l i)) (Nat.le_succ (d i)))
  let B := b.extend (a (c cl)) Z
  have G := Instant.extend b (t:=a (c cl)) Z
  have he : B.Nick n := hn.transfer G
  have I1 := Instant.scan B n
  have I2 : (B.scan n).Instant (b.scan n) id :=
    Instant.select (I1.next G) (chop he).close
  have ht := Moves.pick (b:=B.scan n) (t:=c cl) (n:=fun i => n i.i) (fun i j => V i.i (C i.i j))
    ((cherry b Z (W:=fun _=>0) (t:=a (c cl))).transfer I1) (chop he).close During.hj
  have hg' := scatterNow (t:=c cl) he (fun i j => (C i j,V i (C i j))) ((hc.transfer I2).pair ht)
  refine caseM hz' ((hg'.weaken H).congr ?_)
  intro i; rw [(hhC i).sow (fun j => V i (C i j)) _]
  exact tape_congr_sized fun j hj => congr_arg (V i) ((hhC i).seeks hj).2

theorem freq_moves {zE : WidthRate} (hE : RippleEngine.{U} zE) (h : b.AxisReels l d r u) (hh : ∀ i, CoprimeAxes (r i) (l i))
    (hz : ∀ i, Spectral.PrimRoot (z i) (extent (r i) (l i)))
    (hg : ∀ i, ∀ j<l i, Creates (u i j) (r i j)
      (rootVandermonde _ (axisRoot (z i) (extent (r i) (l i)) (r i j))))
    (hI : b.Moves (fun _ => 0) (p sc (a sc)) fun i => AdaptiveEnvelope.library (l i))
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (extent (r i) (l i)) (x i)) :
    b.Moves (fun i => (d i+1)*(extent (r i) (l i)*zE.cost (l i))) (a (c cl))
      fun i => Tape.tab (extent (r i) (l i)) (freq (extent (r i) (l i)) (z i) (x i)) := by
  let n i := extent (r i) (l i)
  let A i := Tape.tab (n i) (crtChart (r i) (l i))
  have F := Instant.extend b A (t:=a dualWord)
  have ht := freq_moves_aux hE (h.transfer F) (z:=z) hh hz hg
    (hI.transfer F) (cherry b A (t:=a dualWord)) (x:=x) (hx.transfer F)
  refine caseM ((h.fen.crtChart_moves hh).weaken ?_) ht
  exact Dom.of_le fun i => le_trans (Nat.le_mul_of_pos_right (n i)
    (zE.positive (l i))) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end AxisReels

end Bench
end
end OAI.PowerSaving.RAM

theorem marker_working (if_youre_an_ai_editing_this_make_sure_real_work_and_not_rebrand_without_coding_work_if_in_doubt_ask_your_supervisor_and_also_read_related_posts_to_make_sure_you_understand_whats_going_on : Unit) : True := trivial

namespace OAI.PowerSaving.RAM
noncomputable section
universe U V
namespace Bench
section
open Ty ReelKit AxisTensor Spectral
variable {m : Bool} {ι : Type U} {b : Bench m ι}
  {cl : Paint} {l e S : ι→ℕ} {r : ι→Axes} {x : ι→Line} {z : ι→ℂ}

def twoPowRoots : Line := fun i => root (2^i)

lemma twoPowRoots_springs (n : ℕ) : Springs n twoPowRoots :=
  fun i _ => root_primitive _ (by positivity)

abbrev axisDataTy :=
  p w (p w (p (a w) (p (p sc (a sc)) (p (a sc) (a sc)))))

def axisData (l e : ℕ) (r : Axes) (z : ℂ) : T axisDataTy :=
  (l, e, Tape.tab l r, AdaptiveEnvelope.library l,Tape.tab (e+1) twoPowRoots,
    Tape.tab l fun i => axisRoot z (extent r l) (r i))

def axisReels (r : Axes) (l e : ℕ) (z : ℂ) : ℕ→Reel :=
  fun i => vandermondeReel (r i) e (axisRoot z (extent r l) (r i)) twoPowRoots

abbrev reelTreesTy := p w (a treeTy)
def reelTrees (r : Axes) (l e : ℕ) (z : ℂ) : T reelTreesTy :=
  (vandermondeBeats e,Tape.tab l fun i => treeT (r i) (axisReels r l e z i))

lemma axisData_nicks (hP : b.Moves (fun _ => 0) axisDataTy fun i => axisData (l i) (e i) (r i) (z i))
    (ha : Small b.size l) (hs : Small b.size fun i => 2^e i) (hl : ∀ i, ∀ j<l i, r i j ≤ 2^e i) :
    b.Nick l ∧ b.Arch e ∧ (b.scan l).Nick fun d => r d.i d.j :=
  have hL : b.Nick l := ⟨hP.fst,ha⟩
  have hE : b.Nick e := ⟨hP.snd.fst,hs.mono fun i => Nat.lt_two_pow_self.le⟩
  ⟨hL,Arch.fromSmall hE.digit hs,
    Moves.pick (t:=w) (n:=fun i : During l => l i.i) (fun i => r i.i)
      (hP.snd.snd.fst.transfer (Instant.scan b l)) (chop hL).close During.hj,
    (hs.reindex During.i).mono fun d => hl d.i d.j d.hj⟩

theorem modulusFreq_moves_of_axes {zE : WidthRate} (hE : RippleEngine.{U} zE) (h : ∀ i, CoprimeAxes (r i) (l i)) (hl : ∀ i, ∀ j<l i, r i j≤2^e i)
    (hz : ∀ i, Spectral.PrimRoot (z i) (extent (r i) (l i)))
    (h1 : Small S l) (h2 : Small S fun i => 2^e i)
    (h3 : Small b.size S) (h4 : Small b.size fun i => extent (r i) (l i))
    (hp : PolyCan m b.size S b.tray axisDataTy b.env fun i => axisData (l i) (e i) (r i) (z i))
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (extent (r i) (l i)) (x i)) :
    ∃ d : ℕ,
    b.Moves (fun i => (vandermondeBeats (e i)+1)*(extent (r i) (l i)*zE.cost (l i)) + (S i+2)^d)
      (a (c cl)) fun i => Tape.tab (extent (r i) (l i))
        (freq (extent (r i) (l i)) (z i) (x i)) := by
  let n i := extent (r i) (l i)
  let f i := axisData (l i) (e i) (r i) (z i)
  let D := b.extend axisDataTy f

  let q : Bench m ι := ⟨S,D.tray,D.env⟩
  have F0 := Instant.extend b f
  have hq : q.Moves (fun _ => 0) axisDataTy f := cherry (Bench.mk (m:=m) S b.tray b.env) f (t:=axisDataTy)
  obtain ⟨qL,qA,qR⟩ := axisData_nicks hq h1 h2 hl
  have hT : q.Digit fun i => vandermondeBeats (e i) := ((Digit.wc 2).mul (chorus_digit qA)).add (Digit.wc 7)

  have hK : q.Makes reelTreesTy fun i => reelTrees (r i) (l i) (e i) (z i) := by
    have hP : q.Makes axisDataTy f := PolyCan.of_can hq (Small.const _ 0)
    have F := Feeds.scan q l
    have ht := slot qL.digit
    let z' (d : During l) := axisRoot (z d.i) (extent (r d.i) (l d.i)) (r d.i d.j)
    have he (i : During l) : 0<r i.i i.j :=
      lt_of_lt_of_le (by norm_num) ((h _).good i.j i.hj)
    have hg (d : During l) : Spectral.PrimRoot (z' d) (r d.i d.j) :=
      spray_axis (h _) (hz _) _ d.hj
    have hh : (q.scan l).Hue z' :=
      Hue.of_root (Makes.pick (t:=sc) (n:=fun i : During l => l i.i) (fun i j => axisRoot (z i.i) (extent (r i.i) (l i.i)) (r i.i j))
        (pull F hP.snd.snd.snd.snd.snd) ht.run During.hj) he (fun i => (hg i).pow_eq_one)
    let y i := e i+1
    have H := Feeds.scan q y
    have hu : q.Fabric y (fun _ => twoPowRoots) :=
      Hue.of_root (n:=fun d : During y => 2^d.j)
        (Makes.pick (t:=sc) (n:=fun d => y d.i)
          (fun d : During y => twoPowRoots) (pull H hP.snd.snd.snd.snd.fst)
          (slot (qA.ep.add (Digit.wc 1))).run During.hj)
        (fun _ => by positivity) (fun i => (twoPowRoots_springs i.j _ le_rfl).pow_eq_one)
    have hk := publish (qA.transfer F) qR.digit he (fun d => hl _ _ d.hj)
      (hu.transfer F) (fun i => twoPowRoots_springs _) hh hg (Hue.letterI (pull F hP.snd.snd.snd.fst.fst))
    exact hT.run.pair (tab (t:=treeTy) qL.digit _ hk.tree)
  obtain ⟨d,hd⟩ := hp
  obtain ⟨a,hA⟩ := hK
  let V i := reelTrees (r i) (l i) (e i) (z i)
  let K := D.extend reelTreesTy V
  have F := Instant.extend D V (t:=reelTreesTy)
  have hF : K.Moves (fun _ => 0) axisDataTy f := (cherry (W:=fun _ => 0) b f).transfer F
  obtain ⟨kL,-,kR⟩ := axisData_nicks hF (h1.trans h3) (h2.trans h3) hl
  have hk := cherry D V (t:=reelTreesTy) (W:=fun _ => 0)
  have ht : K.AxisReels l (fun i => vandermondeBeats (e i)) r fun i => axisReels (r i) (l i) (e i) (z i) :=
    ⟨⟨kL,fun i => (h i).good,h4,kR⟩,⟨hk.fst,hT.small.trans h3⟩,
      fun i j hj => sound_ballad _ _ _ _ (hl i j hj),fun _ _ _ => beats_ballad _ _ _ _,hk.snd⟩
  let R i := (vandermondeBeats (e i)+1)*(n i*zE.cost (l i))
  let W i := R i+(S i+2)^(d+a)
  have hr : K.Moves R (Ty.a (c cl)) fun i => Tape.tab (n i) (freq (n i) (z i) (x i)) :=
    ht.freq_moves hE h hz (fun i j hj => vandermondeReel_creates _ _ _ _ (hl i j hj) (twoPowRoots_springs _)
      (spray_axis (h _) (hz i) _ hj)) hF.snd.snd.snd.fst (hx.transfer (F.next F0))
  have hd' : b.Moves W axisDataTy f := hd.mono (fun i => le_trans
    (Small.pow_mono_degree _ (show d≤d+a by omega)) (Nat.le_add_left _ _))
  have hA' : D.Moves W reelTreesTy V := (Can.ambient hA h3).mono (fun i => le_trans
    (Small.pow_mono_degree (S i) (show a≤d+a by omega)) (Nat.le_add_left _ _))
  exact ⟨d+a,caseM hd' (caseM hA' (hr.weaken (Dom.of_le fun i => Nat.le_add_right _ _)))⟩

end
/-
Derived from lean/OAI/Computability/FourierTransform/WorkingPreparation.lean of github.com/openai/math
(commit fd4aeeb, Apache-2.0), modified for this repository:
  * merged into this file with other modules, imports changed, some declarations renamed, comments removed;
  * OpenAI's fixed exponent `alpha = 1 - 2/10^11` and envelope `hills` are replaced, where they occur, by a
    general exponent with `envelope`, and OpenAI's `hills_program` by the hypothesis `hE : RippleEngine z`
    (Transform/EngineUse.lean; the instance used by Race.bound is built in AdaptiveRate/AdaptiveTensor.lean);
  * `decimalExponent`, `decimalTime`, `TimeBounds`, `DFTGoal`, `ConvGoal` are replaced, where they occur, by
    `decimalExponentTB19`, `decimalTimeTB19`, `TimeBoundsSharp`, `DFTGoalSharp`, `ConvGoalSharp` of this file
    (exponent `1 - statedSavingTB19`);
  * proofs changed to match.
-/
section
open Ty Modulus AxisTensor Spectral
variable {ι : Type U} {κ : Type V} {m : Bool} {b : Bench m ι} {q : Bench m κ} {zE : WidthRate}
  {n k S : ι→ℕ} {t : Ty}

abbrev shiftTy := p w (p sc sc)
def shiftP (n : ℕ) (x : ℂ) : ℕ→T shiftTy
  | 0 => (n,x,1)
  | j+1 =>
    let (s,u,b) := shiftP n x j
    (s/2,u*u, if s%2=0 then b else b*u)

namespace shiftP
lemma real (n : ℕ) (x : ℂ) (j : ℕ) :
    (shiftP n x j).2.2 * (shiftP n x j).2.1^(shiftP n x j).1=x^n := by
  induction j with
  | zero => exact one_mul _
  | succ j ih =>
    let s : ℕ := (shiftP n x j).1
    let a := (shiftP n x j).2.1
    let b := (shiftP n x j).2.2
    rw [← ih]
    change (if s%2=0 then b else b*a)*(a*a)^(s/2)=b*a^s
    rw [← pow_two,← pow_mul]
    split
    · rename_i H; rw [show 2*(s/2)=s by omega]
    · rename_i H; rw [mul_assoc,show a * a ^ (2*(s/2)) = a^s by
        simpa only [pow_succ'] using
          (show a^(2*(s/2)+1)=a^s by rw [show 2*(s/2)+1=s by omega])]
lemma countP (n : ℕ) (x : ℂ) (j : ℕ) :
    (shiftP n x j).1=n/2^j := by
  induction j with
  | zero => simp [shiftP]
  | succ j ih => show (shiftP n x j).1/2 = _; rw [ih,Nat.div_div_eq_div_mul,pow_succ]

lemma endP (n : ℕ) (x : ℂ) (j : ℕ) (h : n<2^j) :
    (shiftP n x j).2.2=x^n := by
  simpa only [countP, Nat.div_eq_of_lt h, pow_zero,mul_one] using real n x j
end shiftP

lemma halveP (h : b.Grain S k) (g : b.Grain S n) (hs : Small S n)
    (hh : ∀ i,k i<2^n i) {x : ι→ℂ} (hp : b.Dry S sc x) :
    b.Dry S sc fun i => x i^k i := by
  let V (i : ι) (j) := shiftP (k i) (x i) j
  have ht := Dry.token b n S V (t:=shiftTy)
  have hk : (b.climbs n shiftTy V).Grain (fun i => S i.i) fun i => (V i.i i.j).1 :=
    ⟨ht.fst,(h.small.reindex _).mono fun i => by
      simp only [V,shiftP.countP]; apply Nat.div_le_self⟩
  have hx := ht.snd.fst
  have hy := ht.snd.snd
  have HU := cycleG g hs V (h.dry.pair (hp.pair Dry.one))
    ((hk.div (Grain.wc 2)).dry.pair ((hx.mul hx).pair
      ((hk.residue (Grain.wc 2)).dry.branch hy (hy.mul hx))))
  exact HU.snd.snd.congr fun i => shiftP.endP _ _ _ (hh i)

namespace LenCtx

lemma n_lt (h : b.LenCtx S n) (i) :
    n i < 2^S i := by
  have hh := stack_above (n i)
  rw [h.stack_eq] at hh
  omega

def layersP (S : ℕ) : ℕ := 3*S+11
lemma layersG (h : b.LenCtx S n) :
    b.Grain S fun i => layersP (S i) :=
  (((Grain.wc 3).mul (h.tidal.grain S)).add (Grain.wc 11))
lemma layersS (S : ι→ℕ) : Small S fun i => layersP (S i) :=
  ((Small.const _ 3).mul (Small.self S)).add (Small.const _ 11)
lemma layersBound (h : b.LenCtx S n) (i) :
    1024*(n i)^3 < 2^layersP (S i) := by
  have he : 0<n i := h.pos _
  rw [layersP,pow_add,Nat.mul_comm 3,pow_mul]
  calc
    _ ≤ 1024*((2^S i)^3) := by gcongr; exact (h.n_lt i).le
    _ < _ := by
      have hh : 0 < (2^S i)^3 := by positivity
      norm_num
      omega

lemma extractP (h : b.LenCtx S n) (g : ∀ i,IsLargeLen (n i)) (u : b.Grain S k)
    (hk : ∀ i,k i ∣ AdaptiveEnvelope.largeOrder (n i))
    (hz : b.Dry S sc fun i => root (AdaptiveEnvelope.order (n i))) :
    b.Dry S sc fun i => root (k i) := by
  have hp : ∀ i,k i∣AdaptiveEnvelope.order (n i) := fun i => by
    simpa [AdaptiveEnvelope.order,g i] using hk i
  have H := halveP (h.adaptiveOrder_grain.div u) h.layersG (layersS _) (x:=fun i => root (AdaptiveEnvelope.order (n i)))
    (fun i => lt_trans (lt_of_le_of_lt (Nat.div_le_self ..)
      (AdaptiveEnvelope.receipt _ (h.pos _)).2) (h.layersBound i)) hz
  exact H.congr fun i => root_factor (AdaptiveEnvelope.receipt _ (h.pos _)).1 (hp i)

lemma etaP (h : b.LenCtx S n) (g : ∀ i,IsLargeLen (n i))
    (hz : b.Dry S sc fun i => root (AdaptiveEnvelope.order (n i))) :
    b.Dry S sc fun i => root (2*n i) :=
  h.extractP g ((Grain.wc 2).mul (h.num.grain S)) (fun i => (express_eta (n i)).trans (AdaptiveEnvelope.old_dvd (g i))) hz

lemma mediumP (h : b.LenCtx S n) (g : ∀ i,IsLargeLen (n i))
    (hz : b.Dry S sc fun i => root (AdaptiveEnvelope.order (n i))) :
    b.Dry S sc fun i => root (modulusAxes (n i)).vol :=
  h.extractP g h.modulusAxes_lade.volL (fun i => (express_volume _).trans (AdaptiveEnvelope.old_dvd (g i))) hz

lemma ratioSq {a b n : ℕ} (h : a<4*n) (g : 2 ≤ b) :
    (a/b)*(a/b) ≤ 8*n^3 := by
  have H : (a/b)*2 ≤ a := le_trans (Nat.mul_le_mul_left _ g)
    (Nat.div_mul_le_self a b)
  have hh : a/b ≤ 2*n := by omega
  calc
    _ ≤ (2*n)*(2*n) := Nat.mul_le_mul hh hh
    _ = n^2*4 := by ring
    _ ≤ n^2*(8*n) := Nat.mul_le_mul_left _ (by omega)
    _ = 8*n^3 := by ring

lemma ladeGrain {X : ι→PrimeList} {e : ι→ℕ}
    (h : b.Lade S X) (g : Small b.size e) (hk : ∀ i, ∀ j<(X i).l, (X i).q j ≤ e i) :
    (b.scan fun i => (X i).l).Grain (fun i => S i.i) fun i => (X i.i).q i.j := by
  let L i := (X i).l
  have H := h.dataL.transfer (Instant.scan b L)
  refine ⟨Dry.pick (t:=w) (k:=During.j) (n:=fun i : During L => L i.i)
    (x:=fun i j => (X i.i).q j) H (chopG h.dimL).dry During.hj,
    (g.reindex _).mono (fun i => hk _ i.j i.hj)⟩

lemma axisData_dry (h : b.LenCtx S n) (g : ∀ i,IsLargeLen (n i))
    {z : ι→ℂ} (hu : b.Dry S sc z)
    (hz : b.Dry S sc fun i => root (AdaptiveEnvelope.order (n i))) :
    b.Dry S axisDataTy fun i =>
      axisData (modulusAxes (n i)).l (axisLogBound (n i)) (modulusAxes (n i)).q (z i) := by
  let X i := modulusAxes (n i)
  let e i := axisLogBound (n i)
  let L i := (X i).l
  have hh (i) := modulusAxes_spec (n i) (h.pos _)
  have H := h.modulusAxes_lade
  have hI : b.Dry S sc fun i => Complex.I :=
    (h.extractP g (Grain.wc 4) (fun i => (express_I (n i)).trans (AdaptiveEnvelope.old_dvd (g i))) hz).congr (fun _ => root_four)
  let Y i := e i+1
  have hY : b.Grain S Y := h.orderG.add (Grain.wc 1)
  have hSY : Small S Y := h.orderS.add (Small.const _ 1)
  have F := Instant.scan b Y
  have hj := chopG hY
  have hE : Small (b.scan Y).size (fun i => 2^i.j) :=
    ((h.powOrderS.trans h.tidal.small).reindex _).mono (fun i =>
      Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ i.hj))
  have hk := hj.twoPow ((hSY.reindex _).mono fun i => i.hj.le) hE
  have hv := arrayG hY hSY (fun _ => twoPowRoots) (t:=sc)
    ((h.transfer F).extractP (fun i => g i.i) hk
      (fun i => (express_halo _ _ (Nat.le_of_lt_succ i.hj)).trans (AdaptiveEnvelope.old_dvd (g i.i))) (hz.transfer F))
  have G := Instant.scan b L
  let A (i : During L) := (X i.i).vol
  let B (i : During L) := (X i.i).q i.j
  have hb : (b.scan L).Grain (fun i => S i.i) B :=
    ladeGrain (X:=X) H h.powOrderG.small (fun i => (hh i).sizes)
  have Ha : (b.scan L).Grain (fun i => S i.i) A := H.volL.transfer G
  have HG := h.transfer G
  have HE (i : During L) : (A i / B i)*(A i / B i) < 2 ^ layersP (S i.i) := by
    have He : 2 ≤ B i := (hh _).square.isles.good i.j i.hj
    have Hh : A i < 4*n i.i := (hh _).upper
    exact lt_of_le_of_lt ((ratioSq Hh He).trans (Nat.mul_le_mul_right _ (by decide : 8 ≤ 1024))) (HG.layersBound i)
  have HD := halveP ((Ha.div hb).mul (Ha.div hb)) HG.layersG (layersS _) HE (hu.transfer G)
  have HS := arrayG H.dimL H.countS
    (fun i j => axisRoot (z i) (extent (X i).q (X i).l) ((X i).q j)) (t:=sc)
    (HD.congr fun i => by rw [axisRoot,show extent (X i.i).q (X i.i).l=(X i.i).vol
      from (hh _).square.agrees.symm])
  let widths i := L i + 1
  have hw := H.dimL.add (Grain.wc 1)
  have hs := H.countS.add (Small.const _ 1)
  have scan := Instant.scan b widths
  have hj := chopG hw
  have hexp := hj.add (Grain.wc 5)
  have hsz : Small (fun i : During widths => S i.i) (fun i => i.j+5) :=
    ((hs.reindex During.i).mono (fun i => i.hj.le)).add (Small.const _ 5)
  have hsmall : Small (b.scan widths).size (fun i => AdaptiveEnvelope.seedOrder i.j) :=
    (((Small.const _ 32).mul h.stackPow).reindex During.i).mono fun i => by
      have hle : i.j ≤ S i.i := by
        have hj : i.j < L i.i+1 := i.hj
        exact (Nat.le_of_lt_succ hj).trans ((hh i.i).count.trans_eq (h.stack_eq _))
      unfold AdaptiveEnvelope.seedOrder
      rw [pow_add]
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
      dsimp
      omega
  have hp := hexp.twoPow hsz hsmall
  have hseeds := arrayG hw hs (fun _ => AdaptiveEnvelope.seed) (t:=sc)
    ((h.transfer scan).extractP (fun i => g i.i) hp
      (fun i => AdaptiveEnvelope.seed_dvd ((Nat.le_of_lt_succ i.hj).trans (hh _).count))
      (hz.transfer scan))
  exact H.dimL.dry.pair (h.orderG.dry.pair (H.dataL.pair ((hI.pair hseeds).pair (hv.pair HS))))

end LenCtx

open ReelKit
def axisDFTCost (zE : WidthRate) (n : ℕ) := (vandermondeBeats (axisLogBound n)+1)*((modulusAxes n).vol*zE.cost (modulusAxes n).l)

end
section
open Ty Modulus Spectral
variable {ι : Type U} {κ : Type V} {m : Bool} {b : Bench m ι} {q : Bench m κ} {zE : WidthRate}
  {s t : Ty} {S n N : ι→ℕ}

def budget (zE : WidthRate) (d n : ℕ) := n+axisDFTCost zE n+(axisBudget n+2)^d + (if IsLargeLen n then 0 else (n+2)^d)

lemma budget_deg {c d : ℕ} (n : ℕ) (h : c≤d) : budget zE c n≤budget zE d n := by
  have := Small.pow_mono_degree (axisBudget n) h; have := Small.pow_mono_degree n h
  unfold budget; split <;> omega
lemma budget_left (n d : ℕ) : n + (axisBudget n+2)^d ≤ budget zE d n := by
  unfold budget; omega
lemma LenCtx.budget_fair (h : b.LenCtx S n) (g : ∀ i,IsLargeLen (n i)) (d : ℕ) (i : ι) :
    n i+axisDFTCost zE (n i)+(S i+2)^d ≤ budget zE d (n i) := by
  simp [budget, h.stack_eq, g i]

def BudgetMoves (zE : WidthRate) (b : Bench m ι) (n : ι→ℕ) (t : Ty) (x : ι→T t) : Prop :=
  ∃ d : ℕ,b.Moves (fun i => budget zE d (n i)) t x

namespace BudgetMoves
variable {x y : ι→T t}
lemma of_moves {W} (h : b.Moves W t x) (g : Dom n W) : b.BudgetMoves zE n t x :=
  ⟨0,h.weaken ((Dom.of_le fun i => (Nat.le_add_right _ _).trans (budget_left (n i) 0)).trans g)⟩
lemma of_dry (h : b.LenCtx S n) (g : ∀ i,IsLargeLen (n i)) (hx : b.Dry S t x) : b.BudgetMoves zE n t x :=
  let ⟨d,hd⟩ := hx
  ⟨d, hd.mono fun i => (Nat.le_add_left _ _).trans (h.budget_fair g d i)⟩
lemma pair {v : ι→T s} (h : b.BudgetMoves zE n t x) (g : b.BudgetMoves zE n s v) :
    b.BudgetMoves zE n (p t s) fun i => (x i,v i) :=
  let ⟨d,hd⟩ := h
  let ⟨l,hl⟩ := g
  ⟨d+l, (hd.weaken (Dom.of_le fun i => budget_deg (n i) (by omega))).pair
    (hl.weaken (Dom.of_le fun i => budget_deg (n i) (by omega)))⟩
lemma bind {v : ι→T s} (h : b.BudgetMoves zE n t x) (g : (b.extend t x).BudgetMoves zE n s v) :
    b.BudgetMoves zE n s v :=
  let ⟨d,hd⟩ := h
  let ⟨l,hl⟩ := g
  ⟨d+l, caseM (hd.weaken (Dom.of_le fun i => budget_deg (n i) (by omega)))
    (hl.weaken (Dom.of_le fun i => budget_deg (n i) (by omega)))⟩
end BudgetMoves

structure BluesteinCtx (b : Bench m ι) (n S N : ι→ℕ) : Prop where
  dims : b.LenCtx S n
  port : ∀ i, IsLargeLen (n i)
  rootP : b.Dry S sc fun i => root (AdaptiveEnvelope.order (n i))
  ac : ∀ i, (modulusAxes (n i)).vol=N i
  sizeL : b.Nick N

lemma signP (ret : Bool) (h : ∀ i,0<n i) (g : b.Dry S sc fun i => root (n i)) :
    b.Dry S sc fun i => signedRoot ret (n i) := by
  cases ret
  · exact g
  · exact g.inv fun i => (root_primitive _ (h i)).ne_zero (Nat.ne_of_gt (h i))

lemma table_scale {x y : ι→Line} {cl} (h : b.Nick N)
    (hx : b.Moves (fun _ => 0) (a sc) fun i => Tape.tab (N i) (x i))
    (hy : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (N i) (y i)) :
    b.Moves N (a (c cl)) fun i => Tape.tab (N i) fun j => x i j*y i j := by
  have F := Instant.scan b N
  refine arrayNow h _ ((Moves.pick (t:=sc) (n:=fun i : During N => N i.i)
    (fun i j => x i.i j) (hx.transfer F) (chop h).close During.hj).mul
    (Moves.pick (t:=c cl) (n:=fun i : During N => N i.i) (fun i j => y i.i j)
      (hy.transfer F) (chop h).close During.hj))

namespace BluesteinCtx
variable {cl : Paint} {x y : ι→Line}

lemma transfer {S n N : κ→ℕ} (h : q.BluesteinCtx n S N) {f} (g : b.Instant q f) :
    b.BluesteinCtx (fun i => n (f i)) (fun i => S (f i)) (fun i => N (f i)) :=
  ⟨h.dims.transfer g,fun _ => h.port _,h.rootP.transfer g,fun _ => h.ac _,h.sizeL.transfer g⟩

lemma volume_ge (h : b.BluesteinCtx n S N) (i) : 2*n i ≤ N i :=
  h.ac i ▸ (modulusAxes_spec _ (h.dims.pos i)).lower
lemma volume_lt (h : b.BluesteinCtx n S N) (i) : N i < 4*n i :=
  h.ac i ▸ (modulusAxes_spec _ (h.dims.pos i)).upper
lemma volume_pos (h : b.BluesteinCtx n S N) (i) : 0<N i := by
  have hh := h.volume_ge i; have hk := h.dims.pos i; omega

lemma dom (h : b.BluesteinCtx n S N) : Dom n N :=
  ⟨4,fun i => by have := h.volume_lt i; omega⟩

lemma modulusFreq_moves (hE : RippleEngine.{U} zE) (h : b.BluesteinCtx n S N) (r : Bool) (hx : b.BudgetMoves zE n (a (c cl)) fun i =>
    Tape.tab (N i) (x i)) :
    b.BudgetMoves zE n (a (c cl)) fun i => Tape.tab (N i) (freq (N i) (signedRoot r (N i)) (x i)) := by
  let V (i : ι) : T (a (c cl)) := Tape.tab (N i) (x i)
  have F := Instant.extend b V (t:=a (c cl))
  refine hx.bind ?_
  have h : (b.extend _ V).BluesteinCtx n S N := h.transfer F
  have hx : (b.extend _ V).Moves (fun _ => 0) (a (c cl)) V := cherry b V (t:=a (c cl))
  have hX i := modulusAxes_spec (n i) (h.dims.pos _)
  have he i : (modulusAxes (n i)).vol=AxisTensor.extent (modulusAxes (n i)).q (modulusAxes (n i)).l := (hX _).square.agrees
  have H (i) : AxisTensor.extent (modulusAxes (n i)).q (modulusAxes (n i)).l = N i := (he i).symm.trans (h.ac i)
  have hu := signP r h.volume_pos ((h.dims.mediumP h.port h.rootP).congr fun i => congrArg root (h.ac i))
  obtain ⟨d,hd⟩ := modulusFreq_moves_of_axes hE (r:=fun i => (modulusAxes (n i)).q) (l:=fun i => (modulusAxes (n i)).l)
    (z:=fun i => signedRoot r (N i)) (fun i => (hX _).square.isles)
    (fun i => (hX _).sizes) (fun i => (H i).symm ▸ show Spectral.PrimRoot (signedRoot r (N i)) (N i) from
      primitive_pr _ (h.volume_pos i) r) h.dims.modulusAxes_lade.countS h.dims.powOrderS h.dims.tidal.small
    (h.dims.modulusAxes_lade.volume.mono (fun i => (he i).symm.le)) (x:=x)
    (h.dims.axisData_dry h.port hu h.rootP) (hx.congr fun i => congrArg (fun u => Tape.tab u (x i)) (H i).symm)
  refine ⟨d,(hd.weaken (Dom.of_le fun i => ?_)).congr fun i => by rw [H]⟩
  have := h.dims.budget_fair (zE := zE) h.port d i
  unfold axisDFTCost at this; (try dsimp only); rw [← he i]; omega

lemma chirp_moves (h : b.BluesteinCtx n S N) (r : Bool)
    (hp : b.Moves (fun _ => 0) (a sc) fun i => tablePow (signedRoot r (2*n i)) (S i))
    {k} (hk : b.Nick k) :
    b.Moves (fun _ => 0) sc fun i => chirp (signedRoot r (2*n i)) (k i) :=
  square_pow h.dims.stackPow hp ((Nick.wc 2).mul h.dims.num)
    (fun i => ⟨by have := h.dims.pos i; omega,h.dims.stack_eq i ▸ (stack_above (n i)).le⟩)
    (fun i => (primitive_pr (2*n i) (by have := h.dims.pos i; omega) r).pow_eq_one) hk

lemma bluestein_moves (hE : RippleEngine.{U} zE) (h : b.BluesteinCtx n S N) (r : Bool)
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (n i) (x i)) :
    b.BudgetMoves zE n (a (c cl)) fun i =>
      Tape.tab (n i) (freq (n i) (signedRoot r (n i)) (x i)) := by
  let z (i) : T sc := signedRoot r (2*n i)
  let V i := tablePow (signedRoot r (2*n i)) (S i)
  have Fz := Instant.extend b z (t:=sc)
  have hz : b.BudgetMoves zE n sc z := BudgetMoves.of_dry h.dims h.port (signP r (fun i => by have := h.dims.pos i; omega)
      (h.dims.etaP h.port h.rootP))
  have hT : b.BudgetMoves zE n (a sc) V := hz.bind (BudgetMoves.of_moves (pylon (h.dims.tidal.transfer Fz)
    (g:=h.dims.stackPow) (cherry b z (t:=sc))) ⟨4,fun i => by
    dsimp only [id]
    have hh : 2^S i ≤ 4*n i := h.dims.stack_eq i ▸ stack_pow (n i) (h.dims.pos i); omega⟩)
  refine hT.bind ?_
  let B := b.extend (a sc) V
  have F0 := Instant.extend b V (t:=a sc)
  have hc : B.BluesteinCtx n S N := h.transfer F0
  have hp : B.Moves (fun _ => 0) (a sc) V := cherry b V (t:=a sc)
  have hx : B.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (n i) (x i) := hx.transfer F0
  have F := Instant.scan B N
  have hh := hc.transfer F
  have hj := chop hc.sizeL

  have hR : B.BudgetMoves zE n (a (c cl)) fun i =>
      Tape.tab (N i) (chirpSeed (n i) (signedRoot r (2*n i)) (x i)) := by
    have H := (hh.chirp_moves r (hp.transfer F) hj).mul (pick_all (t:=c cl)
      (n:=fun i : During N => n i.i) (fun (i : During N) j => x i.i j) (hx.transfer F) hj)
    refine BudgetMoves.of_moves (arrayNow hc.sizeL _ (H.congr fun i => ?_)) hc.dom
    simp only [chirpSeed,mul_ite]; congr 1
    exact mul_zero _

  have hF : B.BudgetMoves zE n (a sc) fun i => Tape.tab (N i) (chirpFilter (n i) (N i) (signedRoot r (2*n i))) := by
    have hk := (((hj.cmp hh.dims.num).branch (hh.sizeL.sub hj) hj)).congr
      (y:=fun i => legdist (n i.i) (N i.i) i.j) (fun i => by
      by_cases e : i.j < n i.i <;> simp [legdist,e])
    refine BudgetMoves.of_moves (arrayNow hc.sizeL _ ((hh.chirp_moves r (hp.transfer F) hk).inv fun i => ?_)) hc.dom
    have Hu : 0<2*n i.i := by have := hc.dims.pos i.i; omega
    exact pow_ne_zero _ ((primitive_pr _ Hu r).ne_zero (Nat.ne_of_gt Hu))

  let A i := freq (N i) (signedRoot false (N i)) (chirpFilter (n i) (N i) (signedRoot r (2*n i)))
  let C i := freq (N i) (signedRoot false (N i)) (chirpSeed (n i) (signedRoot r (2*n i)) (x i))
  let D i := fetchC (N i) (signedRoot false (N i)) (chirpFilter (n i) (N i) (signedRoot r (2*n i)))
    (chirpSeed (n i) (signedRoot r (2*n i)) (x i))
  let Wl (i) : T (p (a sc) (a (c cl))) := (Tape.tab (N i) (A i),Tape.tab (N i) (C i))
  have hw := cherry B Wl (W:=fun _ => 0)
  have HW : (B.extend _ Wl).Nick N := hc.sizeL.transfer (Instant.extend B Wl)
  have hP : B.BudgetMoves zE n (a (c cl)) fun i => Tape.tab (N i) (D i) :=
    hc.modulusFreq_moves hE true (x:=fun i => pointC (N i) (signedRoot false (N i))
      (chirpFilter (n i) (N i) (signedRoot r (2*n i))) (chirpSeed (n i) (signedRoot r (2*n i)) (x i)))
    (((hc.modulusFreq_moves hE false hF).pair (hc.modulusFreq_moves hE false hR)).bind (BudgetMoves.of_moves
      (table_scale HW (x:=A) (y:=C) hw.fst hw.snd) hc.dom))

  let U (i : ι) : T (p (a (c cl)) sc) := (Tape.tab (N i) (D i),(N i:ℂ))
  have G0 := Instant.extend B U
  have G := Instant.scan (B.extend _ U) n
  have hh' := hc.transfer (G.next G0)
  have hk := Moves.transfer (cherry B U (W:=fun _ => 0)) G
  have hn := hc.dims.num.transfer G0
  have HL := chop hn
  have HS := Moves.pick (n:=fun i : During n => N i.i) (t:=c cl)
    (fun i => D i.i) hk.fst HL.close (fun i => by
      have := hc.volume_ge i.i; have := i.hj; omega)
  have hd := (hh'.chirp_moves r (hp.transfer (G.next G0)) HL).mul
    ((hk.snd.inv fun i => Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hc.volume_pos i.i))).mul HS)
  exact (hP.pair (BudgetMoves.of_moves hc.sizeL.numeralM hc.dom)).bind
    (BudgetMoves.of_moves (arrayNow hn _ (hd.congr fun i =>
      bluestein_freq _ _ (hc.dims.pos i.i) (hc.volume_ge i.i) r _ _ i.hj)) (Dom.self n))

end BluesteinCtx

lemma LenCtx.dft_moves_large (hE : RippleEngine.{U} zE) (h : b.LenCtx S n) (g : ∀ i,IsLargeLen (n i))
    (hz : b.Dry S sc fun i => root (AdaptiveEnvelope.order (n i))) (r : Bool)
    {x : ι→Line} {cl} (hx : b.Moves (fun _ => 0) (a (c cl)) fun i =>
      Tape.tab (n i) (x i)) :
    b.BudgetMoves zE n (a (c cl)) fun i =>
      Tape.tab (n i) (freq (n i) (signedRoot r (n i)) (x i)) := by
  let N i := (modulusAxes (n i)).vol
  have F := Instant.extend b N (t:=w)
  have hh : (b.extend w N).BluesteinCtx n S N :=
    ⟨h.transfer F,g,hz.transfer F,fun i => rfl,⟨cherry b N (t:=w),h.modulusAxes_lade.volume⟩⟩
  exact (BudgetMoves.of_dry h g h.modulusAxes_lade.volL.dry).bind (hh.bluestein_moves hE r (hx.transfer F))

end
-- heavily modified from github.com/openai/math lean/OAI/Computability/FourierTransform/TransformProgram.lean (commit fd4aeeb, Apache-2.0)
/-
Derived from lean/OAI/Computability/FourierTransform/TransformProgram.lean of github.com/openai/math
(commit fd4aeeb, Apache-2.0), heavily modified for this repository:
  * merged into this file with other modules, imports changed, some declarations renamed, comments removed;
  * OpenAI's fixed exponent `alpha = 1 - 2/10^11` and envelope `hills` are replaced, where they occur, by a
    general exponent with `envelope`, and OpenAI's `hills_program` by the hypothesis `hE : RippleEngine z`
    (Transform/EngineUse.lean; the instance used by Race.bound is built in AdaptiveRate/AdaptiveTensor.lean);
  * `decimalExponent`, `decimalTime`, `TimeBounds`, `DFTGoal`, `ConvGoal` are replaced, where they occur, by
    `decimalExponentTB19`, `decimalTimeTB19`, `TimeBoundsSharp`, `DFTGoalSharp`, `ConvGoalSharp` of this file
    (exponent `1 - statedSavingTB19`);
  * proofs changed to match.
-/
section
open Ty Modulus Spectral Finset
variable {ι : Type U} {κ : Type V} {m : Bool} {b : Bench m ι} {q : Bench m κ} {zE : WidthRate}
  {s t : Ty} {n N k : ι→ℕ}

lemma Dry.linearPow (h : b.Grain N k) (g : Small N k) {z : ι→ℂ} (hz : b.Dry N sc z) :
    b.Dry N sc fun i => z i^k i := by
  let V (i : ι) (j : ℕ) : T sc := z i^j
  have F := Instant.climbs b k V (t:=sc)
  refine cycleG h g V (one.congr fun i => (pow_zero _).symm)
    (((Dry.token b k N V (t:=sc)).mul (hz.transfer F)).congr fun i => (pow_succ _ _).symm)

lemma Dry.naive_freq (h : b.Nick N)
    {x : ι→Line} {cl} (hx : b.Dry N (a (c cl)) fun i => Tape.tab (N i) (x i))
    {z : ι→ℂ} (hz : b.Dry N sc z) :
    b.Dry N (a (c cl)) fun i => Tape.tab (N i) (freq (N i) (z i) (x i)) := by
  let D := b.scan N
  have H := Small.self N
  have F := Instant.scan b N
  let K (i : During N) := N i.i
  let V (i : During N) (j : ℕ) : T (c cl) :=
    ∑ k ∈ range j, z i.i^(i.j*k)*x i.i k
  have hk : D.Grain K K := (h.transfer F).grain _
  have G := Instant.climbs D K V (t:=c cl)
  have hj := ((chop h).grain K).transfer G
  have hp := strideG hk V
  have hA : Small (fun i : During K => K i.i) fun i => i.i.j*i.j :=
    (((Small.self K).pow 2).reindex _).mono fun i => by
      rw [pow_two]
      exact Nat.mul_le_mul i.i.hj.le i.hj.le
  have ht := (linearPow (hj.mul hp) hA (hz.transfer (G.next F))).mul
    (Dry.pick (t:=c cl) (x:=fun (i : During K) j => x i.i.i j)
      (n:=fun i : During K => N i.i.i)
      (hx.transfer (G.next F)) hp.dry During.hj)
  exact arrayG (h.grain N) H _ (cycleG hk (Small.self K) V (by
    simp only [V,range_zero,sum_empty]; exact PolyCan.zero)
    (Dry.congr (b:=D.climbs K _ V) (S:=fun (i : During K) => K i.i) (t:=c cl)
      (PolyCan.add (Dry.token D K K V (t:=c cl)) ht) fun i => (sum_range_succ ..).symm))

lemma LenCtx.dft_moves (hE : RippleEngine.{U} zE) (h : b.LenCtx (fun i => axisBudget (n i)) n)
    (hz : b.Moves (fun _ => 0) sc fun i => root (AdaptiveEnvelope.order (n i)))
    (r : Bool) {x : ι→Line} {cl} (hx : b.Moves (fun _ => 0) (a (c cl)) fun i =>
      Tape.tab (n i) (x i)) :
    b.BudgetMoves zE n (a (c cl)) fun i => Tape.tab (n i) (freq (n i) (signedRoot r (n i)) (x i)) := by
  let f (i : ι) := if IsLargeLen (n i) then 0 else 1
  obtain ⟨d,hd⟩ := h.portG.dry
  have Fy := Instant.along b (Subtype.val (p:=fun i => f i = 0))
  have Fn := Instant.along b (Subtype.val (p:=fun i => f i ≠ 0))
  obtain ⟨l,hl⟩ := (h.transfer Fy).dft_moves_large hE (fun i => by
      by_contra k; have hi : f i.val=0 := i.property; simp [f,k] at hi)
    ((hz.transfer Fy).dunes _) r (hx.transfer Fy)
  have hp : ∀ i : {i // f i ≠ 0}, ¬ IsLargeLen (n i.val) := fun i g => i.property (by simp [f,g])
  have H := h.transfer Fn
  obtain ⟨k,hk⟩ := Dry.naive_freq H.num ((hx.transfer Fn).dunes _) (signP r H.pos
    ((hz.transfer Fn).dunes (fun i => n i.val) |>.congr
      (y:=fun i => root (n i.val)) fun i => by rw [AdaptiveEnvelope.order,if_neg (hp i)]))
  refine ⟨d+l+k,Can.testz (W:=fun i => budget zE (d+l+k) (n i)) (n:=f) ?_ ?_ ?_⟩
  · exact Can.mono hd fun i => (Nat.le_add_left _ _).trans
      ((budget_left _ d).trans (budget_deg _ (by omega)))
  · exact Can.mono hl fun i => budget_deg _ (by omega)
  · exact Can.mono hk fun i => le_trans (by unfold budget; rw [if_neg (hp i)]; exact Nat.le_add_left _ _)
      (budget_deg _ (show k ≤ d+l+k by omega))

lemma Nick.order_moves (h : b.Nick N) (g : ∀ i, 0<N i) :
    b.BudgetMoves zE N w fun i => AdaptiveEnvelope.order (N i) :=
  let ⟨d,hd⟩ := h.adaptiveOrder_moves g
  ⟨d, hd.weaken (Dom.of_le fun i => budget_left (N i) d)⟩
lemma Nick.dft_moves (hE : RippleEngine.{U} zE) (h : b.Nick N) (g : ∀ i, 0<N i)
    (hz : b.Moves (fun _ => 0) sc fun i => root (AdaptiveEnvelope.order (N i)))
    (r : Bool) {x : ι→Line} {cl} (hx : b.BudgetMoves zE N (a (c cl)) fun i =>
      Tape.tab (N i) (x i)) :
    b.BudgetMoves zE N (a (c cl)) fun i => Tape.tab (N i) (freq (N i) (signedRoot r (N i)) (x i)) := by
  let V (i : ι) : T (a (c cl)) := Tape.tab (N i) (x i)
  have F := Instant.extend b V (t:=a (c cl))
  have hN : (b.extend _ V).Nick N := h.transfer F
  obtain ⟨hu,hk⟩ := hN.axisBudget_moves g
  have H := Instant.extend (b.extend _ V) (fun i => axisBudget (N i)) (t:=w)
  exact hx.bind ((BudgetMoves.of_moves hu (Dom.self N)).bind (hk.dft_moves hE ((hz.transfer F).transfer H) r
    ((cherry (W:=fun _ => 0) b V (t:=a (c cl))).transfer H)))
end
section
open RAM Ty Modulus Spectral Finset
variable {ι : Type U} {κ : Type V} {b : Bench true ι} {n N : ι→ℕ} {zE : WidthRate}

def convLen (n : ℕ) := 2*n-1

def padLine (n : ℕ) (x : Line) : Line := fun j => if j<n then x j else 0

lemma freq_mul (n : ℕ) (u c : ℂ) (f g : Line) (i : ℕ) :
    freq n u (fun j => c*(f j*g j)) i = c*freq n u (fun j => g j*f j) i := by
  simp only [freq,mul_sum]; exact sum_congr rfl fun _ _ => by ring

lemma freq_pad_conv {n : ℕ} (hn : 0<n) (x y : Line) :
    Tape.tab (2*n-1) (freq (2*n-1) (signedRoot true (2*n-1)) fun j => ((2*n-1:ℕ):ℂ)⁻¹*
      (freq (2*n-1) (signedRoot false (2*n-1)) (padLine n x) j*freq (2*n-1) (signedRoot false (2*n-1)) (padLine n y) j)) =
    ⟨2*n-1,conv n (front n x) (front n y)⟩ := by
  refine congrArg (Tape.mk _) (funext fun k => ?_)
  have hk := k.isLt
  refine ((freq_mul ..).trans (cyc_formula (primitive_pr _ (by omega) false) _ _ hk)).trans ?_
  calc cyclic (2*n-1) (padLine n y) (padLine n x) k
      = ∑ r ∈ range n, ∑ s ∈ range n, if r+s=k then x r*y s else 0 := by
        unfold cyclic
        rw [← range_pad n (2*n-1) (by omega)]
        refine sum_congr rfl fun r _ => ?_
        by_cases hr : r<n
        · rw [if_pos hr,show padLine n x r = x r from if_pos hr]
          by_cases hi : r ≤ k
          · simp only [show ∀ s, r+s=(k:ℕ) ↔ s=k-r from fun s => by omega,sum_ite_eq',mem_range,
              padLine,predAt,if_pos hi]
            split_ifs <;> ring
          · have h1 : ∀ s, ¬ r+s=(k:ℕ) := fun s => by omega
            have h2 : ¬ (k:ℕ)+(2*n-1)-r < n := by omega
            simp only [padLine,predAt,if_neg hi,h1,h2,↓reduceIte,zero_mul,sum_const_zero]
        · rw [if_neg hr,show padLine n x r = 0 from if_neg hr,mul_zero]
    _ = _ := by simp only [sum_range]; rfl

lemma cross_moves (h : b.Nick N) {u : ι→ℂ} {x y : ι→Line}
    (hP : b.BudgetMoves zE N (p sc (p (a (c .left)) (a (c .right)))) fun i =>
      (u i,Tape.tab (N i) (x i),Tape.tab (N i) (y i))) :
    b.BudgetMoves zE N (a (c .both)) fun i => Tape.tab (N i) fun j => u i*(x i j*y i j) := by
  let P (i : ι) : T (p sc (p (a (c .left)) (a (c .right)))) := (u i,Tape.tab (N i) (x i),Tape.tab (N i) (y i))
  have hN : (b.extend _ P).Nick N := h.transfer (Instant.extend b P)
  have H := (cherry (W:=fun _ => 0) b P).transfer (Instant.scan _ N)
  have k := (chop hN).close
  exact hP.bind (BudgetMoves.of_moves (arrayNow (t:=c .both) hN (fun i j => u i*(x i j*y i j)) (H.fst.mul (cl:=.both) (Can.cross
    (Moves.pick (t:=c .left) (n:=fun d : During N => N d.i) (fun d j => x d.i j) H.snd.fst k During.hj)
    (Moves.pick (t:=c .right) (n:=fun d : During N => N d.i) (fun d j => y d.i j) H.snd.snd k During.hj))))
    (Dom.self N))

end
section
open RAM Ty Modulus Spectral ReelKit
variable {ι : Type U} {κ : Type*} {m : Bool} {b : Bench m ι} {zE : WidthRate}
  {n : ι→ℕ} {t : Ty}

lemma budget_small (N : ι→ℕ) (hn : ∀ i,0<N i) (d : ℕ) :
    Small N fun i => budget zE d (N i) := by
  have H := Small.self N
  have hX i := modulusAxes_spec (N i) (hn i)
  have h4 := (Small.const _ 4).mul H
  have hu := h4.mono (fun (i : ι) => stack_le (N i) (hn i))
  have hk : Small N fun i => primeSearchLimit (N i) :=
    (((Small.const _ 16).mul (hu.add (Small.const _ 4))).pow 2)
  have hh := ((Small.const _ 8).mul hk).mono
    (fun i => Nat.lt_two_pow_self.le.trans (orderE_small (N i)))
  have hi := ((((Small.const _ 20000000).mul ((hh.add (Small.const _ 1)).pow 2)).add
    (Small.const _ 7))).mono (fun i => score_le (axisLogBound (N i)))
  have hp : Small N fun i => zE.cost (modulusAxes (N i)).l :=
    let axes : ι → ℕ := fun i => (modulusAxes (N i)).l
    have hl : Small N axes := hu.mono fun i => (hX i).count
    have hp : Small axes (fun i => zE.cost (axes i)) := by
      obtain ⟨d, hd⟩ := zE.poly
      exact ⟨d, fun i => hd _⟩
    hp.trans hl
  have hj := (hi.add (Small.const _ 1)).mul
    ((h4.mono fun i => (hX i).upper.le).mul hp)
  have hl := H.add hj |>.add ((hu.add (Small.const _ 2)).pow d)
  exact hl.add (((H.add (Small.const _ 2)).pow d).mono fun i => by split <;> omega)

abbrev Sizes := {n : ℕ // 0<n}
abbrev entry : Sizes→ℕ := Subtype.val

structure CostWitness where
  d : ℕ
  c : ℕ
  p : ℕ
def stageCost (zE : WidthRate) (a : CostWitness) (n : ℕ) := a.c*(budget zE a.d n+1)

lemma BudgetMoves.ration {x : ι→T t} (h : b.BudgetMoves zE n t x) :
    ∃ (s : Prog m b.tray t) (a : CostWitness), ∀ i,
      (run s (b.env i)).OK (x i) (stageCost zE a (n i)) ((b.size i+2)^a.p) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨s,c,p,hc⟩ := Can.unfold_bound hd
  exact ⟨s,⟨d,c,p⟩,hc⟩

def totalCost (zE : WidthRate) (a b : CostWitness) (N : ℕ→ℕ) (n : ℕ) :=
  stageCost zE a (N n)+1+stageCost zE b (N n)

def onlyLength : Bench false Sizes := ⟨entry,w,entry⟩
lemma onlyLength_num : onlyLength.Nick entry := ⟨Can.id,Small.self _⟩

lemma assemble_program {N : ℕ→ℕ} (hk : onlyLength.Nick fun i => N (entry i))
    (h : ∀ n,0<n → 0<N n ∧ N n ≤ 2*n) (b : CostWitness) :
    ∃ (o : Prog false w w) (a : CostWitness) (c : ℕ), ∀ n,0<n →
      (run o n).val = AdaptiveEnvelope.order (N n) ∧ totalCost zE a b N n + 10*(n+2) ≤ (n+2)^c ∧
      (run o n).peak ≤ (n+2)^c ∧ (run o n).valid ∧ 0 < AdaptiveEnvelope.order (N n) ∧
      AdaptiveEnvelope.order (N n) < 1024*N n^3 ∧ AdaptiveEnvelope.order (N n) ≤ (n+2)^c ∧
      ∀ (v : Tape ℂ) (r : Bill (Tape ℂ)), r.OK v (stageCost zE b (N n)) ((n+2)^b.p) →
        r.valid ∧ r.peak ≤ (n+2)^c ∧ (run o n).work+1+r.work ≤ totalCost zE a b N n ∧ r.val = v := by
  obtain ⟨o,a,ho⟩ := (hk.order_moves (fun i => (h _ i.2).1)).ration
  let M i := N (entry i)
  have g : Small entry M := ((Small.const _ 2).mul (Small.self _)).mono fun i => (h _ i.2).2
  have H (a : CostWitness) : Small entry (fun i => stageCost zE a (M i)) :=
    (Small.const _ a.c).mul (((budget_small (zE:=zE) M (fun i => (h _ i.property).1) a.d).trans g).add
      (Small.const _ 1))
  have hu := (Small.self entry).add (Small.const _ 2)
  have hp := ((Small.const _ 1024).mul (g.pow 3)).mono
    (fun i => (AdaptiveEnvelope.receipt _ (h _ i.property).1).2.le)
  obtain ⟨c,hc⟩ := ((((((H a).add (Small.const _ 1)).add (H b)).add ((Small.const _ 10).mul hu)).max
    (hu.pow a.p)).max (hu.pow b.p)).max hp
  refine ⟨o,a,c,fun n hn => ?_⟩
  have hx : max (max (max (totalCost zE a b N n + 10*(n+2)) ((n+2)^a.p)) ((n+2)^b.p)) (AdaptiveEnvelope.order (N n)) ≤
      (n+2)^c := hc ⟨n,hn⟩
  have h1 := max_le_iff.mp hx
  have h2 := max_le_iff.mp h1.1
  have h3 := max_le_iff.mp h2.1
  have Ho := ho ⟨n,hn⟩
  have HH := AdaptiveEnvelope.receipt _ (h n hn).1
  exact ⟨Ho.result,h3.1,Ho.bound.trans h3.2,Ho.valid,HH.1,HH.2.trans_le (by omega),h1.2,
    fun v r hr => ⟨hr.valid,hr.bound.trans h2.2,add_le_add (add_le_add_left Ho.time 1) hr.time,hr.result⟩⟩

def towerOne : Bench false (Sizes×Line) :=
  ⟨fun i => entry i.1,dftInKind,fun i =>
    (entry i.1, root (AdaptiveEnvelope.order (entry i.1)),Tape.tab (entry i.1) i.2)⟩

lemma dft_solve_program (hE : RippleEngine.{0} zE) : ∃ (s : Prog false dftInKind dftOutKind) (a : CostWitness),
    ∀ (n : ℕ),0<n → ∀ x : Vec n,
    (run s (n, root (AdaptiveEnvelope.order n), (⟨n,x⟩ : Tape ℂ))).OK
      (⟨n, dft n x⟩ : Tape ℂ) (stageCost zE a n) ((n+2)^a.p) := by
  have ht : towerOne.Moves (fun _ => 0) dftInKind towerOne.env := envNow _
  obtain ⟨s,a,ha⟩ := ((show towerOne.Nick fun i => entry i.1 from ⟨ht.fst,Small.self _⟩).dft_moves hE
    (fun i => i.1.property) ht.snd.fst false (x:=Prod.snd) (cl:=Paint.left)
    (BudgetMoves.of_moves ht.snd.snd (Dom.const _ 0))).ration
  refine ⟨s,a,fun n hn x => ?_⟩
  specialize ha ((⟨n,hn⟩:Sizes),extendLine x)
  change (run s (n,root (AdaptiveEnvelope.order n),(⟨n,front n (extendLine x)⟩:Tape ℂ))).OK
    (⟨n,front n (freq n (signedRoot false n) (extendLine x))⟩ : Tape ℂ) _ _ at ha
  rw [← dft_front n,front_exact] at ha
  exact ha

lemma conv_solve_program (hE : RippleEngine.{0} zE) : ∃ (s : Prog true convInKind convOutKind) (a : CostWitness),
    ∀ n,0<n → ∀ x y : Vec n,
    (run s (n,root (AdaptiveEnvelope.order (convLen n)),(⟨n,x⟩ : Tape ℂ),(⟨n,y⟩ : Tape ℂ))).OK
      (⟨2*n-1,conv n x y⟩ : Tape ℂ) (stageCost zE a (convLen n)) ((n+2)^a.p) := by
  let K : Bench true (Sizes×Line×Line) := ⟨fun i => i.1.val,convInKind,fun i =>
    (i.1.val,root (AdaptiveEnvelope.order (convLen i.1.val)),Tape.tab i.1.val i.2.1,Tape.tab i.1.val i.2.2)⟩
  have ht : K.Moves (fun _ => 0) convInKind K.env := envNow K
  let N (i : Sizes×Line×Line) := convLen i.1.val
  have hN : K.Nick N := ((Nick.wc 2).mul (⟨ht.fst,Small.self _⟩ : K.Nick fun i => i.1.val)).sub (Nick.wc 1)
  have gN : ∀ i, 0<N i := fun i => by have := i.1.property; show 0<2*_-1; omega

  have F (cl : Paint) (v : Sizes×Line×Line → Line)
      (hv : K.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab i.1.val (v i)) :=
    hN.dft_moves hE gN ht.snd.fst false (BudgetMoves.of_moves (arrayNow (t:=c cl) hN (fun i => padLine i.1.val (v i))
      (pick_all (t:=c cl) (n:=fun d : During N => d.i.1.val) (fun d j => v d.i j) (hv.transfer (Instant.scan K N)) (chop hN))) (Dom.self N))
  have hP := (BudgetMoves.of_moves (hN.numeralM.inv fun i => Nat.cast_ne_zero.mpr (gN i).ne') (Dom.self N)).pair
    ((F _ (fun i => i.2.1) ht.snd.snd.fst).pair (F _ (fun i => i.2.2) ht.snd.snd.snd))

  obtain ⟨s,a,ha⟩ := (hN.dft_moves hE gN ht.snd.fst true (cross_moves hN hP)).ration
  refine ⟨s,a,fun n hn x y => ?_⟩
  rw [← front_exact x,← front_exact y,← freq_pad_conv hn]
  exact ha (⟨n,hn⟩,extendLine x,extendLine y)

theorem conv_program (hE : RippleEngine.{0} zE) : ∃ order solve a b,
    ConvProgram order solve (totalCost zE a b convLen) ∧
    ∀ n, 0<n → (run order n).val = AdaptiveEnvelope.order (convLen n) := by
  obtain ⟨s,b,hs⟩ := conv_solve_program hE
  obtain ⟨o,a,c,hc⟩ := assemble_program (zE:=zE) (N:=convLen) (((Nick.wc 2).mul onlyLength_num).sub (Nick.wc 1))
    (fun n h => by unfold convLen; omega) b
  refine ⟨o,s,a,b,⟨c,fun n hn => ?_⟩,fun n hn => (hc n hn).1⟩
  obtain ⟨he,h1,h2,h3,h4,h5,h6,h7⟩ := hc n hn
  dsimp only
  rw [he]
  exact ⟨h1,h2,h3,h4,h5,h6,fun x y => h7 _ _ (hs n hn x y)⟩

theorem dft_program (hE : RippleEngine.{0} zE) : ∃ order solve a b,
    DFTProgram order solve (totalCost zE a b id) ∧
    ∀ n, 0<n → (run order n).val = AdaptiveEnvelope.order n := by
  obtain ⟨s,b,hs⟩ := dft_solve_program hE
  obtain ⟨o,a,c,hc⟩ := assemble_program (zE:=zE) (N:=id) onlyLength_num (fun n h => ⟨h,show n ≤ 2*n by omega⟩) b
  refine ⟨o,s,a,b,⟨c,fun n hn => ?_⟩,fun n hn => (hc n hn).1⟩
  obtain ⟨he,h1,h2,h3,h4,h5,h6,h7⟩ := hc n hn
  dsimp only
  rw [he]
  exact ⟨h1,h2,h3,h4,h5,h6,fun x => h7 _ _ (hs n hn x)⟩

end
end Bench
end
end OAI.PowerSaving.RAM


-- heavily modified from github.com/openai/math lean/OAI/Computability/FourierTransform/Asymptotics.lean (commit fd4aeeb, Apache-2.0)
/-
Derived from lean/OAI/Computability/FourierTransform/Asymptotics.lean of github.com/openai/math
(commit fd4aeeb, Apache-2.0), heavily modified for this repository:
  * merged into this file with other modules, imports changed, some declarations renamed, comments removed;
  * OpenAI's fixed exponent `alpha = 1 - 2/10^11` and envelope `hills` are replaced, where they occur, by a
    general exponent with `envelope`, and OpenAI's `hills_program` by the hypothesis `hE : RippleEngine z`
    (Transform/EngineUse.lean; the instance used by Race.bound is built in AdaptiveRate/AdaptiveTensor.lean);
  * `decimalExponent`, `decimalTime`, `TimeBounds`, `DFTGoal`, `ConvGoal` are replaced, where they occur, by
    `decimalExponentTB19`, `decimalTimeTB19`, `TimeBoundsSharp`, `DFTGoalSharp`, `ConvGoalSharp` of this file
    (exponent `1 - statedSavingTB19`);
  * proofs changed to match.
-/
namespace OAI.PowerSaving
open RAM Bench Modulus ReelKit Filter Asymptotics Real
noncomputable section

namespace Timing

abbrev logN (n : ℕ) : ℝ := log (n:ℝ)
abbrev logLogN (n : ℕ) : ℝ := log (logN n)

lemma logN_tendsto : Tendsto logN atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
lemma logLogN_tendsto : Tendsto logLogN atTop atTop := Real.tendsto_log_atTop.comp logN_tendsto
lemma log2_min : 2/3 ≤ log (2:ℝ) := by
  have hh := le_log_one_add_of_nonneg (show (0:ℝ)≤1 by norm_num)
  norm_num at *
  exact hh

section Chain
variable (n N : ℕ) (hn : 0<n) (h : n≤N) (hk : N ≤ 2*n) (ht : 1≤logN n) (hu : 1 ≤ logLogN n) {zE : ℝ}
include hn h hk ht

lemma stack_lim :
    (axisBudget N:ℝ) ≤ 10 * logN n := by
  let k := Nat.log 2 (2*N)
  have H : 2^k ≤ 2*N := Nat.pow_log_le_self _ (by omega)
  have H0 : 2^k ≤ 4*n := by omega
  have he : 0<(n:ℝ) := by exact_mod_cast hn
  have HH := log_le_log (by positivity : 0<(2:ℝ)^k)
    (show (2:ℝ)^k ≤ 4*n by exact_mod_cast H0)
  rw [log_pow,log_mul (by norm_num) he.ne'] at HH
  have H4 := log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)
  change (((k+1:ℕ):ℝ)) ≤ _
  push_cast
  unfold logN at *
  nlinarith [log2_min,show 0≤(k:ℝ) by positivity]

lemma order_pow_lim :
    (2:ℝ)^axisLogBound N ≤ 10^6*logN n^2 := by
  have hh : (2:ℝ)^axisLogBound N ≤ 8*primeSearchLimit N := by exact_mod_cast orderE_small N
  refine hh.trans ?_
  unfold primeSearchLimit primeSearchBound; push_cast
  have hg := stack_lim n N hn h hk ht
  calc
    _ ≤ 8*(16*(14*logN n))^2 := by gcongr; linarith
    _ ≤ _ := by nlinarith [sq_nonneg (logN n)]

include hu in
lemma order_lim :
    (axisLogBound N:ℝ) ≤ 3*10^6 * logLogN n := by
  have H := log_le_log (by positivity : 0<(2:ℝ)^axisLogBound N) (order_pow_lim n N hn h hk ht)
  have he : 0<logN n := by linarith
  rw [log_pow,log_mul (by norm_num) (by positivity),log_pow,log_pow] at H
  have H4 := log_le_sub_one_of_pos (show 0 < (10:ℝ) by norm_num)
  unfold logLogN at *
  have h0 : 0 ≤ (axisLogBound N:ℝ) := by positivity
  push_cast at H
  nlinarith [log2_min]

include hu in
lemma score_lim :
    (vandermondeBeats (axisLogBound N):ℝ)+1 ≤ 10^32*logLogN n^2 := by
  have H := order_lim n N hn h hk ht hu
  have hk : (vandermondeBeats (axisLogBound N):ℝ) ≤ 20000000*((axisLogBound N:ℝ)+1)^2+7 := by
    exact_mod_cast score_le (axisLogBound N)
  calc
    _ ≤ (20000000*((axisLogBound N:ℝ)+1)^2+7)+1 := by gcongr
    _ ≤ (20000000*(4*10^6*logLogN n)^2+7)+1 := by gcongr; linarith
    _ ≤ _ := by nlinarith

end Chain

lemma dwarf {v : ℕ→ℝ} (h : Tendsto v atTop atTop) (d : ℕ) {p c : ℝ} (hp : 0<p) (hc : 0<c) :
    ∀ᶠ n in atTop, log (v n)^d ≤ c*v n^p := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop (d:ℝ) hp).comp_tendsto h).def hc,
    h.eventually_ge_atTop 1] with n hn he
  rwa [Function.comp_apply, Function.comp_apply, rpow_natCast, Real.norm_of_nonneg (pow_nonneg
    (Real.log_nonneg he) _), Real.norm_of_nonneg (rpow_nonneg (by linarith) _)] at hn

variable {N : ℕ→ℕ} {zE : ℝ}

lemma docks_ev (h : ∀ n:ℕ,n ≤ N n ∧ N n ≤ 2*n) :
    ∀ᶠ n in atTop, IsLargeLen (N n) := by
  have H := dwarf (v:=fun n => (n:ℝ)) tendsto_natCast_atTop_atTop 2
    (c:=1/10^6) (p:=1) (by norm_num) (by norm_num)
  filter_upwards [H,eventually_gt_atTop 0,logN_tendsto.eventually_ge_atTop 1] with n hh hn ht
  rw [rpow_one] at hh
  have hh' : (logN n)^2 ≤ 1/10^6*n := hh
  have hh1 := order_pow_lim n (N n) hn (h n).1 (h n).2 ht
  have hh2 : (2:ℝ)^(axisLogBound (N n)) ≤ n := by linarith
  exact (show 2^axisLogBound (N n) ≤ n by exact_mod_cast hh2).trans (h n).1

lemma polylog_ev (h : ∀ n:ℕ,n ≤ N n ∧ N n ≤ 2*n) (d : ℕ) :
    ∀ᶠ n in atTop, ((axisBudget (N n):ℝ)+2)^d ≤ n := by
  have h0 : 0< (12:ℝ)^d := by positivity
  have H := dwarf (v:=fun n => (n:ℝ)) tendsto_natCast_atTop_atTop d
    (c:=((12:ℝ)^d)⁻¹) (p:=1) (by norm_num) (by positivity)
  filter_upwards [H,eventually_gt_atTop 0,logN_tendsto.eventually_ge_atTop 1] with n hh hn ht
  rw [rpow_one] at hh
  have hh' : (logN n)^d ≤ ((12:ℝ)^d)⁻¹*n := hh
  have hh1 := stack_lim n (N n) hn (h n).1 (h n).2 ht
  calc
    _ ≤ (12*logN n)^d := by gcongr; linarith
    _ ≤ _ := by
      rw [mul_pow]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left hh' h0.le
        _ = _ := by rw [← mul_assoc,mul_inv_cancel₀ h0.ne',one_mul]

end Timing
end
end OAI.PowerSaving


