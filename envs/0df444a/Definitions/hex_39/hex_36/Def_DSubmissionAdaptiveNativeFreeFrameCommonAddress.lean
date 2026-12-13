-- Prove2me | Definitions.hex_39.hex_36.Def_DSubmissionAdaptiveNativeFreeFrameCommonAddress
-- name    : DSubmissionAdaptiveNativeFreeFrameCommonAddress
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:59:02.290825+00:00
-- url     : https://prove2.me/theorems/3936c73a-8c6b-55f7-ae61-6f7ad86e3a6f
-- title:
--   D module Submission.AdaptiveNative.FreeFrameCommonAddress
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_37.hex_42.Def_DSubmissionAdaptiveNativeFreeFrameNumericEntry

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Equality of actual packed common addresses

The low and high bits at the source and their physically rotated partners
at the destination enumerate the shared canonical coordinates in the same
order. Thus equality of integer addresses is exactly equality of the two
opposite fields, including across all packed columns. -/
namespace AdaptiveDFT.FreeFrameCommonAddress
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open AdaptiveLabelFrames (Bit)
open FreeFramePackedAlign (Head Tail)
open LinearAuxiliaryMatrixRAM (pack pack_bound)
open LinearPhysicalRouteRAM (Shape join)
open FreeFrameSignedAddresses (keyWord)
noncomputable section
variable {H K : Type*}

def ordered {n : ℕ} (e : H ≃ Fin n) (v : Space H) : Space (Fin n) := fun j => v (e.symm j)

theorem pack_inj {n : ℕ} (u v : Space (Fin n)) (h : pack u=pack v) : u=v := (bits n).inj h

theorem order_inj {n : ℕ} (e : H ≃ Fin n) (u v : Space H) (h : pack (ordered e u)=pack (ordered e v)) : u=v := by
  have he := congrFun (pack_inj _ _ h)
  funext j
  simpa [ordered] using he (e j)

theorem order_eq {n m : ℕ} (a : H ≃ Fin n) (b : H ≃ Fin m)
    (h : ∀ j, (a j).val=(b j).val) (u : Space H) : pack (ordered a u)=pack (ordered b u) := by
  let : Fintype H := Fintype.ofEquiv (Fin n) a.symm
  simp only [pack,bits_loc]
  rw [←a.sum_comp,←b.sum_comp]
  simp [ordered,h]

/-- The index comparison needed by the physical destination rotation. -/
structure Compatible (s t : Shape) (h : H ≃ Head s.chart) (k : K ≃ Tail s.chart)
    (u : K ≃ Head t.chart) (v : H ≃ Tail t.chart) : Prop where
  low : ∀ j, (h j).val=(v j).val
  high : ∀ j, (k j).val=(u j).val

def key (s : Shape) (dst : Bool) (h : H ≃ Head s.chart) (k : K ≃ Tail s.chart) (a : Space H × Space K) :=
  keyWord s dst (ordered h a.1,ordered k a.2)

theorem stride (s t : Shape) (h : H ≃ Head s.chart) (v : H ≃ Tail t.chart) : s.chart.F=t.complement := by
  have hw := Fintype.card_congr (h.symm.trans v)
  simp only [Head,Tail,Fintype.card_fin] at hw
  simp [LinearPhysicalChartsRAM.Layout.F,Shape.complement,LinearPhysicalChartsRAM.Layout.R,hw,pow_add,mul_comm]

/-- Exact integer-address equality for a forward source half and the
opposite destination half of a shared chart. -/
theorem matching (s t : Shape) (h : H ≃ Head s.chart) (k : K ≃ Tail s.chart)
    (u : K ≃ Head t.chart) (v : H ≃ Tail t.chart) (hc : Compatible s t h k u v)
    (a : Space H × Space K) (b : Space K × Space H) :
    key s false h k a=key t true u v b ↔ a.1=b.2 ∧ a.2=b.1 := by
  let F := s.chart.F
  let lo := fun x => pack (ordered h x)
  let hi := fun x => pack (ordered k x)
  have hp : 0<F := Nat.two_pow_pos _
  have hlow (x : Space H) : lo x<F := pack_bound _
  have he : key t true u v b=join F (lo b.2) (hi b.1) := by
    change join t.complement (pack (ordered v b.2)) (pack (ordered u b.1))=_
    rw [←stride s t h v,←order_eq h v hc.low,←order_eq k u hc.high]
  rw [he]
  change join F (lo a.1) (hi a.2)=join F (lo b.2) (hi b.1) ↔ _
  constructor
  · intro eq
    have el := congrArg (·%F) eq
    have eh := congrArg (·/F) eq
    simp only [join,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hlow _)] at el
    simp only [join,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (hlow _),zero_add] at eh
    exact ⟨order_inj h _ _ el,order_inj k _ _ eh⟩
  · rintro ⟨el,eh⟩; rw [el,eh]

theorem word_bound (s : Shape) (h : H ≃ Head s.chart) (k : K ≃ Tail s.chart) (a : Space H × Space K) :
    key s false h k a<s.chart.N := by
  change pack (ordered h a.1)+s.chart.F*pack (ordered k a.2)<_
  have hn : s.chart.N=s.chart.F*2^(s.chart.r+s.chart.tailBits+1) := by simp [LinearPhysicalChartsRAM.Layout.N,LinearPhysicalChartsRAM.Layout.d,LinearPhysicalChartsRAM.Layout.F,pow_add,mul_assoc]
  rw [hn]
  have hm := Nat.mul_le_mul_left s.chart.F (Nat.succ_le_of_lt (pack_bound (ordered k a.2)))
  rw [Nat.mul_succ] at hm
  have hl : pack (ordered h a.1)<s.chart.F := pack_bound _
  omega

theorem serial_injective {n f : ℕ} {x y : Fin f → ℕ} (hx : ∀ i, x i<n) (hy : ∀ i,y i<n)
    (he : FreeFrameSignedAddresses.serial n x=FreeFrameSignedAddresses.serial n y) : x=y := by
  let D := (Layout.std f).digits (Layout.std n)
  let X := fun i => (⟨x i,hx i⟩:Fin n)
  let Y := fun i => (⟨y i,hy i⟩:Fin n)
  have hD (v : Fin f → Fin n) : D.loc v=FreeFrameSignedAddresses.serial n (fun i => (v i).val) := Layout.digits_code _ _ _
  have eq := D.inj ((hD X).trans (he.trans (hD Y).symm))
  funext i
  exact congrArg Fin.val (congrFun eq i)

/-- The common half words packed over every column agree precisely under
the cross-field tests at every column. -/
theorem packed_matching {f : ℕ} (s t : Shape) (h : H ≃ Head s.chart) (k : K ≃ Tail s.chart)
    (u : K ≃ Head t.chart) (v : H ≃ Tail t.chart) (hc : Compatible s t h k u v)
    (a : Fin f → Space H × Space K) (b : Fin f → Space K × Space H) :
    FreeFrameSignedAddresses.serial s.chart.N (fun i => key s false h k (a i))=
      FreeFrameSignedAddresses.serial s.chart.N (fun i => key t true u v (b i)) ↔
      ∀ i, (a i).1=(b i).2 ∧ (a i).2=(b i).1 := by
  have he (i : Fin f) : key s false h k ((b i).2,(b i).1)=key t true u v (b i) := (matching s t h k u v hc _ _).mpr ⟨rfl,rfl⟩
  constructor
  · intro eq
    have hu := serial_injective (fun i => word_bound s h k (a i)) (fun i => (he i).symm ▸ word_bound s h k ((b i).2,(b i).1)) eq
    exact fun i => (matching s t h k u v hc _ _).mp (congrFun hu i)
  · intro eq
    exact congrArg (FreeFrameSignedAddresses.serial s.chart.N) (funext (fun i => (matching s t h k u v hc _ _).mpr (eq i)))

theorem join_lt {b t x y : ℕ} (hx : x<b) (hy : y<t) : join b x y<b*t := by
  have h := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hy)
  rw [Nat.mul_succ] at h
  dsimp [join]; omega
theorem div_lt {b t x : ℕ} (hb : 0<b) (hx : x<b*t) : x/b<t :=
  (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [mul_comm] using hx)

open LinearPhysicalRouteRAM (place spectator active parts_place) in
theorem half_bound (s : Shape) {a e : ℕ} (ha : a<s.chart.N) (he : e<s.J*s.K) :
    place s.J s.K a e<s.span := by
  have hJ : 0<s.J := Nat.two_pow_pos _
  have hN : s.chart.N=2*s.T := by
    unfold LinearPhysicalChartsRAM.Layout.N LinearPhysicalChartsRAM.Layout.d Shape.T
    rw [pow_succ,mul_comm]
  exact join_lt (Nat.mod_lt _ hJ) (join_lt (Nat.mod_lt _ (by decide : 0<2))
    (join_lt (div_lt hJ he) (div_lt (by decide : 0<2) (hN ▸ ha))))

/-- Two original spectator halves accompany the active words at a fixed
query. This is the exact integer layout used by `compiled`. -/
def physical (s : Shape) (x y : ℕ) (e : ℕ×ℕ) :=
  join s.span (LinearPhysicalRouteRAM.place s.J s.K x e.1) (LinearPhysicalRouteRAM.place s.J s.K y e.2)

theorem physical_inj (s : Shape) (x y z w : ℕ) (e g : ℕ×ℕ) (hx : x<s.chart.N) (hz : z<s.chart.N)
    (he : e.1<s.J*s.K ∧ e.2<s.J*s.K) (hg : g.1<s.J*s.K ∧ g.2<s.J*s.K) :
    physical s x y e=physical s z w g ↔ x=z ∧ y=w ∧ e=g := by
  constructor
  · intro h
    have hJ : 0<s.J := Nat.two_pow_pos _
    have hpos : 0<s.span := by unfold Shape.span Shape.J Shape.K Shape.T; positivity
    let place := LinearPhysicalRouteRAM.place s.J s.K
    have el := congrArg (·%s.span) h
    have er := congrArg (·/s.span) h
    simp only [physical,join,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (half_bound s hx he.1),Nat.mod_eq_of_lt (half_bound s hz hg.1)] at el
    simp only [physical,join,Nat.add_mul_div_left _ _ hpos,Nat.div_eq_of_lt (half_bound s hx he.1),Nat.div_eq_of_lt (half_bound s hz hg.1),zero_add] at er
    have half {a b c d : ℕ} (hc : c<s.J*s.K) (hd : d<s.J*s.K) (eq : place a c=place b d) : a=b ∧ c=d := by
      have h1 := LinearPhysicalRouteRAM.parts_place s.J s.K a c hJ hc
      have h2 := LinearPhysicalRouteRAM.parts_place s.J s.K b d hJ hd
      exact ⟨h1.1.symm.trans ((congrArg (LinearPhysicalRouteRAM.active s.J s.K) eq).trans h2.1),
        h1.2.symm.trans ((congrArg (LinearPhysicalRouteRAM.spectator s.J s.K) eq).trans h2.2)⟩
    obtain ⟨h1,h2⟩ := half he.1 hg.1 el
    obtain ⟨h3,h4⟩ := half he.2 hg.2 er
    exact ⟨h1,h3,Prod.ext h2 h4⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

/-- On the original two-half physical digit, equality imposes precisely the
two crossed shared-key tests and equality of the unswapped spectators. -/
theorem physical_matching (s t : Shape) (h : H ≃ Head s.chart) (k : K ≃ Tail s.chart)
    (u : K ≃ Head t.chart) (v : H ≃ Tail t.chart) (hc : Compatible s t h k u v)
    (x y : Space H × Space K) (z w : Space K × Space H) (e g : ℕ×ℕ)
    (he : e.1<s.J*s.K ∧ e.2<s.J*s.K) (hg : g.1<s.J*s.K ∧ g.2<s.J*s.K) :
    physical s (key s false h k x) (key s false h k y) e=physical s (key t true u v w) (key t true u v z) g ↔
    (x.1=w.2 ∧ x.2=w.1) ∧ (y.1=z.2 ∧ y.2=z.1) ∧ e=g := by
  have hw := (matching s t h k u v hc (w.2,w.1) w).mpr ⟨rfl,rfl⟩
  rw [physical_inj s _ _ _ _ e g (word_bound s h k x) (hw ▸ word_bound s h k (w.2,w.1)) he hg,
    matching s t h k u v hc,matching s t h k u v hc]

open OAI.PowerSaving.RAM
open LinearPhysicalRouteRAM (active spectator compileDigit)
/-- Pull the two live fields of an actual unsigned row back to the common
coordinate numbering. The sign uses its own numeric lookup. -/
def live (s : Shape) (h : H ≃ Head s.chart) (k : K ≃ Tail s.chart) (x : ℕ) : Space H × Space K :=
  let i := active s.J s.K x
  let z := (FreeFramePackedAlign.slice s.chart 0 i).key (FreeFramePackedAlign.freq s.chart i)
  (z.1 ∘ h,z.2 ∘ k)

theorem restore (s : Shape) (d : Bool) (h : H ≃ Head s.chart) (k : K ≃ Tail s.chart) (x : ℕ) :
    let i := LinearPhysicalRouteRAM.active s.J s.K x
    key s d h k (live s h k x) = keyWord s d ((FreeFramePackedAlign.slice s.chart 0 i).key (FreeFramePackedAlign.freq s.chart i)) := by
  intro i
  unfold key
  apply congrArg (keyWord s d)
  apply Prod.ext <;> funext j <;> simp [ordered,live,i]

theorem spectator_lt (s : Shape) (x : ℕ) :
    LinearPhysicalRouteRAM.spectator s.J s.K x<s.J*s.K :=
  join_lt (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_lt _ (Nat.two_pow_pos _))

/-- Direct comparison of reads in the verifier's two generated signed
tables, at arbitrary source and destination inputs of the same physical
shape. The spectators and all four crossed canonical fields are necessary
and sufficient. -/
theorem compiler_matching (s t : Shape) (hs : s.chart.Valid) (ht : t.chart.Valid)
    (hsd : s.destination=false) (htd : t.destination=true)
    (lh : s.lowBits=t.lowBits) (hh : s.highBits=t.highBits)
    (h : H ≃ Head s.chart) (k : K ≃ Tail s.chart) (u : K ≃ Head t.chart) (v : H ≃ Tail t.chart)
    (hc : Compatible s t h k u v) (x y z w : ℕ) (hx : x<s.span) (hy : y<s.span) (hz : z<t.span) (hw : w<t.span) :
    let xp := live s h k x
    let xd := live s h k y
    let yp := live t u v z
    let yd := live t u v w
    ((run compileDigit (s.words,s.chart.words)).val.look (join s.span x y) (0,0)).1=
        ((run compileDigit (t.words,t.chart.words)).val.look (join t.span z w) (0,0)).1 ↔
      (xp.1=yd.2 ∧ xp.2=yd.1) ∧ (xd.1=yp.2 ∧ xd.2=yp.1) ∧
        (spectator s.J s.K x,spectator s.J s.K y)=(spectator t.J t.K z,spectator t.J t.K w) := by
  intro xp xd yp yd
  let e := (spectator s.J s.K x,spectator s.J s.K y)
  let g := (spectator t.J t.K z,spectator t.J t.K w)
  have hJ : s.J=t.J := congrArg (2^·) lh
  have hK : s.K=t.K := congrArg (2^·) hh
  have h1 := Fintype.card_congr (h.symm.trans v)
  have h2 := Fintype.card_congr (k.symm.trans u)
  simp only [Head,Tail,Fintype.card_fin] at h1 h2
  have hT : s.T=t.T := by unfold Shape.T; congr 1; omega
  have hspan : s.span=t.span := by simp only [Shape.span,hJ,hK,hT]
  have hsrc := (FreeFrameSignedAddresses.compiled s hs x y hx hy 0 0).1
  have hdst := (FreeFrameSignedAddresses.compiled t ht z w hz hw 0 0).1
  simp only [hsd,Bool.false_eq_true,ite_false] at hsrc
  simp only [htd,ite_true] at hdst
  have hSm : ((run compileDigit (s.words,s.chart.words)).val.look (join s.span x y) (0,0)).1=
      physical s (key s false h k xp) (key s false h k xd) e := by
    rw [hsrc]; unfold physical; rw [restore s false h k x,restore s false h k y]
  have hTm : ((run compileDigit (t.words,t.chart.words)).val.look (join t.span z w) (0,0)).1=
      physical s (key t true u v yd) (key t true u v yp) g := by
    rw [hdst]; unfold physical; rw [restore t true u v w,restore t true u v z,hspan,hJ,hK]
  rw [hSm,hTm]
  exact physical_matching s t h k u v hc xp xd yp yd e g ⟨spectator_lt s x,spectator_lt s y⟩
    (hJ.symm ▸ hK.symm ▸ And.intro (spectator_lt t z) (spectator_lt t w))

/-- Tensor lifting preserves the exact same match test independently on
every column of the complete generated verifier tables. -/
theorem compiler_columns_matching {f : ℕ} (s t : Shape) (hs : s.chart.Valid) (ht : t.chart.Valid)
    (hsd : s.destination=false) (htd : t.destination=true) (lh : s.lowBits=t.lowBits) (hh : s.highBits=t.highBits)
    (h : H ≃ Head s.chart) (k : K ≃ Tail s.chart) (u : K ≃ Head t.chart) (v : H ≃ Tail t.chart)
    (hc : Compatible s t h k u v) (x y z w : Fin f → ℕ)
    (hx : ∀ i, x i<s.span) (hy : ∀ i, y i<s.span) (hz : ∀ i, z i<t.span) (hw : ∀ i, w i<t.span) :
    let ix := FreeFrameSignedAddresses.serial s.V (fun i => join s.span (x i) (y i))
    let iy := FreeFrameSignedAddresses.serial t.V (fun i => join t.span (z i) (w i))
    ((run LinearPhysicalRouteRAM.compile ((s.words,s.chart.words),f)).val.look ix (0,0)).1=
      ((run LinearPhysicalRouteRAM.compile ((t.words,t.chart.words),f)).val.look iy (0,0)).1 ↔
      ∀ i, let xp := live s h k (x i)
           let xd := live s h k (y i)
           let yp := live t u v (z i)
           let yd := live t u v (w i)
           (xp.1=yd.2 ∧ xp.2=yd.1) ∧ (xd.1=yp.2 ∧ xd.2=yp.1) ∧
           (spectator s.J s.K (x i),spectator s.J s.K (y i))=(spectator t.J t.K (z i),spectator t.J t.K (w i)) := by
  intro ix iy
  let a := fun i => join s.span (x i) (y i)
  let b := fun i => join t.span (z i) (w i)
  have ha (i) : a i<s.V := join_lt (hx i) (hy i)
  have hb (i) : b i<t.V := join_lt (hz i) (hw i)
  have h1 := Fintype.card_congr (h.symm.trans v)
  have h2 := Fintype.card_congr (k.symm.trans u)
  simp only [Head,Tail,Fintype.card_fin] at h1 h2
  have hT : s.T=t.T := by unfold Shape.T; congr 1; omega
  have hV : s.V=t.V := by simp [Shape.V,Shape.span,Shape.J,Shape.K,lh,hh,hT]
  let val (r : Shape) (i : ℕ) := ((run compileDigit (r.words,r.chart.words)).val.look i (0,0)).1
  have bound (r : Shape) (hr : r.chart.Valid) (i : ℕ) (hi : i<r.V) : val r i<r.V := by
    unfold val; rw [(LinearPhysicalRouteRAM.compileDigit_ok r hr).result]
    exact (r.digits_bounded hr i hi).1
  have hA := (FreeFrameSignedAddresses.compiled_columns s hs f a ha).1
  have hB := (FreeFrameSignedAddresses.compiled_columns t ht f b hb).1
  rw [hA,hB]
  change FreeFrameSignedAddresses.serial s.V (fun i => val s (a i))=FreeFrameSignedAddresses.serial t.V (fun i => val t (b i)) ↔ _
  rw [←hV]
  constructor
  · intro eq i
    have e := serial_injective (fun j => bound s hs (a j) (ha j)) (fun j => (bound t ht (b j) (hb j)).trans_le hV.ge) eq
    exact (compiler_matching s t hs ht hsd htd lh hh h k u v hc _ _ _ _ (hx i) (hy i) (hz i) (hw i)).mp (congrFun e i)
  · intro he
    apply congrArg (FreeFrameSignedAddresses.serial s.V)
    funext i
    exact (compiler_matching s t hs ht hsd htd lh hh h k u v hc _ _ _ _ (hx i) (hy i) (hz i) (hw i)).mpr (he i)

end
end AdaptiveDFT.FreeFrameCommonAddress


