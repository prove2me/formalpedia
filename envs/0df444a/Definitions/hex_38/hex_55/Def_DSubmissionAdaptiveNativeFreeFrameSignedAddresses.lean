-- Prove2me | Definitions.hex_38.hex_55.Def_DSubmissionAdaptiveNativeFreeFrameSignedAddresses
-- name    : DSubmissionAdaptiveNativeFreeFrameSignedAddresses
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:49:25.879467+00:00
-- url     : https://prove2.me/theorems/3855a82e-f166-5074-84d2-f9093c42a258
-- title:
--   D module Submission.AdaptiveNative.FreeFrameSignedAddresses
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_9a.hex_0a.Def_DSubmissionAdaptiveNativeFreeFrameCompiledKernel

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Actual source and destination row addresses and signs

The source packs its local frequency first. The destination packs its fixed
residue first and crosses the two active halves. Spectators stay in their
respective incoming halves on both sides. -/
namespace AdaptiveDFT.FreeFrameSignedAddresses
open OAI.PowerSaving Binary RAM
open AdaptiveLabelFrames (Bit)
open FreeFramePackedAlign (Head Tail fields slice freq align_fields align_phase)
open LinearPhysicalChartCorrectness (bit)
open LinearPhysicalChartsRAM (align)
open LinearPhysicalRouteRAM (Shape join active place spectator compileDigit)
open LinearAuxiliaryMatrixRAM (pack bits_pack)
noncomputable section

theorem pack_read (n x : ℕ) (hx : x<2^n) : pack (fun j : Fin n => bit x j)=x := by
  obtain ⟨v,hv⟩ := (bits n).onto ⟨x,hx⟩
  change pack v=x at hv
  rw [←hv]
  exact congrArg pack (funext (bits_pack v))

/-- Numeric word for the abstract shared half key, in the route's physical order. -/
def keyWord (s : Shape) (d : Bool) (key : Space (Head s.chart) × Space (Tail s.chart)) :=
  if d then join s.complement (pack key.2) (pack key.1) else join s.chart.F (pack key.1) (pack key.2)

theorem word_fields (s : Shape) (d : Bool) (w : ℕ) (hw : w<s.chart.N) :
    keyWord s d (fields s.chart w)=(if d then s.rotate w else w) := by
  have hF : 0<s.chart.F := Nat.two_pow_pos _
  have hN : s.chart.N=s.chart.F*2^(s.chart.r+s.chart.tailBits+1) := by
    simp [LinearPhysicalChartsRAM.Layout.N,LinearPhysicalChartsRAM.Layout.d,LinearPhysicalChartsRAM.Layout.F,pow_add,mul_assoc]
  have hT : w/s.chart.F<2^(s.chart.r+s.chart.tailBits+1) := (Nat.div_lt_iff_lt_mul hF).mpr (by simpa [hN,mul_comm] using hw)
  have hh := pack_read s.chart.h (w%s.chart.F) (Nat.mod_lt w hF)
  simp only [keyWord,fields,hh,pack_read _ _ hT]
  cases d
  · exact Nat.mod_add_div _ _
  · rfl

theorem aligned_bound (s : Shape) (hs : s.chart.Valid) (i : ℕ) (hi : i<s.chart.N) :
    (align s.chart.F s.chart.R s.chart.endpoint s.chart.covector i).1<s.chart.N := by
  have h := (s.chart.cells_bounded hs i hi).1
  simpa [LinearPhysicalChartsRAM.Layout.cells,Tape.look_tab,hi] using h

theorem key_word (s : Shape) (hs : s.chart.Valid) (i : ℕ) (hi : i<s.chart.N) (u : Space (Head s.chart)) (d : Bool) :
    keyWord s d ((slice s.chart u i).key (freq s.chart i))=
      (if d then s.rotate (align s.chart.F s.chart.R s.chart.endpoint s.chart.covector i).1
       else (align s.chart.F s.chart.R s.chart.endpoint s.chart.covector i).1) := by
  rw [←align_fields]
  exact word_fields s d _ (aligned_bound s hs i hi)

/-- Read the verifier's actual signed digit. Both address fields are the
packed half keys used in the Walsh factor, including the rotation and swap
on destination rows. The sign is the sum of its two translations and chirp. -/
theorem compiled (s : Shape) (hs : s.chart.Valid) (x y : ℕ) (hx : x<s.span) (hy : y<s.span)
    (u v : Space (Head s.chart)) :
    let l := s.chart
    let a := active s.J s.K x
    let b := active s.J s.K y
    let X := slice l u a
    let Y := slice l v b
    let U := X.key (freq l a)
    let V := Y.key (freq l b)
    let z := (run compileDigit (s.words,l.words)).val.look (join s.span x y) (0,0)
    z.1=join s.span
      (place s.J s.K (if s.destination then keyWord s true V else keyWord s false U) (spectator s.J s.K x))
      (place s.J s.K (if s.destination then keyWord s true U else keyWord s false V) (spectator s.J s.K y)) ∧
    (z.2:Bit)=dot (freq l a) X.shift+dot (freq l b) Y.shift+((x/s.J%2:ℕ):Bit)*((y/s.J%2:ℕ):Bit) := by
  intro l a b X Y U V z
  refine ⟨?_,FreeFramePackedAlign.compiled_phase s hs x y hx hy u v⟩
  dsimp only [z]
  rw [LinearPhysicalRouteRAM.compileDigit_at s hs hx hy]
  have ha := LinearPhysicalRouteRAM.active_lt s hx
  have hb := LinearPhysicalRouteRAM.active_lt s hy
  have hA (d : Bool) : keyWord s d U = _ := key_word s hs a ha u d
  have hB (d : Bool) : keyWord s d V = _ := key_word s hs b hb v d
  cases s.destination <;> simp only [Bool.false_eq_true,ite_false,ite_true,hA,hB,a,b]

/-- Little-endian radix address, with the zero-index column least significant. -/
def serial {f : ℕ} (n : ℕ) (v : Fin f → ℕ) := ∑ i, v i*n^i.val

theorem serial_succ {f : ℕ} (n : ℕ) (v : Fin (f+1) → ℕ) :
    serial n v=serial n (fun j => v j.castSucc)+v (Fin.last f)*n^f := by
  unfold serial
  rw [Fin.sum_univ_castSucc]
  rfl

theorem serial_lt {f n : ℕ} (v : Fin f → ℕ) (hv : ∀ j, v j<n) :
    serial n v<n^f := by
  induction f with
  | zero => simp [serial]
  | succ f ih =>
    rw [serial_succ,pow_succ]
    have hl := ih (fun j => v j.castSucc) (fun j => hv j.castSucc)
    have hm := Nat.mul_le_mul_left (n^f) (Nat.succ_le_of_lt (hv (Fin.last f)))
    rw [Nat.mul_succ,Nat.mul_comm (n^f) (v (Fin.last f))] at hm
    omega

open AdaptiveSignedRoutingRAM (liftColumns liftColumns_len liftSpec) in
/-- Read a verifier-generated tensor lift at every packed input. Output
addresses use the same radix order and signs add in the binary field. -/
theorem lift_read (D : Tape (ℕ×ℕ)) (hD : 0<D.len) {f : ℕ} (x : Fin f → ℕ) (hx : ∀ j, x j<D.len) :
    let z := (liftColumns D f).look (serial D.len x) (0,0)
    z.1=serial D.len (fun j => (D.look (x j) (0,0)).1) ∧
      (z.2:Bit)=∑ j, ((D.look (x j) (0,0)).2:Bit) := by
  induction f with
  | zero => simp [serial,liftColumns,Tape.look_tab]
  | succ f ih =>
    let v := fun j : Fin f => x j.castSucc
    let N := D.len^f
    let d := x (Fin.last f)
    let r := serial D.len v
    have hr : r<N := serial_lt v fun j => hx j.castSucc
    have hN : 0<N := pow_pos hD _
    have htop : serial D.len x<D.len*N := by simpa [N,pow_succ,mul_comm] using serial_lt x hx
    have hloc : serial D.len x=r+N*d := by rw [serial_succ]; dsimp [r,N,d,v]; rw [mul_comm (x (Fin.last f))]
    have hlo := ih v (fun j => hx j.castSucc)
    dsimp only at hlo ⊢
    rw [liftColumns,Tape.look_tab,liftColumns_len,if_pos htop]
    simp only [liftSpec,liftColumns_len]
    have hm : (serial D.len x)%N=r := by rw [hloc]; simp [Nat.mod_eq_of_lt hr]
    have hd : (serial D.len x)/N=d := by rw [hloc,Nat.add_mul_div_left r d hN,Nat.div_eq_of_lt hr,zero_add]
    change ((D.look (serial D.len x/N) (0,0)).1*N+((liftColumns D f).look (serial D.len x%N) (0,0)).1=_) ∧
      (((((D.look (serial D.len x/N) (0,0)).2+((liftColumns D f).look (serial D.len x%N) (0,0)).2)%2:ℕ):Bit)=_)
    rw [hm,hd,hlo.1,serial_succ,ZMod.natCast_mod,Nat.cast_add,hlo.2,Fin.sum_univ_castSucc]
    exact ⟨add_comm _ _,add_comm _ _⟩

/-- The complete generated physical table, including any number of columns,
is the packed sequence of the signed digit reads in `compiled`. -/
theorem compiled_columns (s : Shape) (hs : s.chart.Valid) (f : ℕ) (x : Fin f → ℕ) (hx : ∀ j, x j<s.V) :
    let D := (run compileDigit (s.words,s.chart.words)).val
    let z := (run LinearPhysicalRouteRAM.compile ((s.words,s.chart.words),f)).val.look (serial s.V x) (0,0)
    z.1=serial s.V (fun j => (D.look (x j) (0,0)).1) ∧ (z.2:Bit)=∑ j, ((D.look (x j) (0,0)).2:Bit) := by
  dsimp only
  rw [(LinearPhysicalRouteRAM.compile_ok s hs f).result,(LinearPhysicalRouteRAM.compileDigit_ok s hs).result]
  have hv : 0<s.V := by unfold Shape.V Shape.span Shape.J Shape.K Shape.T; positivity
  exact lift_read s.digits hv x hx

end
end AdaptiveDFT.FreeFrameSignedAddresses


