-- Prove2me | Definitions.hex_a2.hex_cb.Def_DSubmissionAdaptiveNativeLinearPhysicalRouteRAM
-- name    : DSubmissionAdaptiveNativeLinearPhysicalRouteRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:53:19.638346+00:00
-- url     : https://prove2.me/theorems/a2cbca62-2e24-5375-983f-c9ecfc09aa65
-- title:
--   D module Submission.AdaptiveNative.LinearPhysicalRouteRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_2d.hex_c4.Def_DSubmissionAdaptiveNativeLinearPhysicalChartsRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Physical signed free-endpoint routing

A half digit has four successive bit fields: low spectators, the chosen count
bit, high spectators, then the auxiliary bits. The two packed halves share a
signed alignment table. Destination reads rotate the frequency block to the
high end before interchanging the active parts. -/

namespace AdaptiveDFT.LinearPhysicalRouteRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open LinearPhysicalChartsRAM (Layout)
open AdaptiveSignedRoutingRAM (Cell liftColumns bounded injectiveAddress)
noncomputable section

def join (b x y : ℕ) := x+b*y
theorem low {b x : ℕ} (hx : x<b) (y : ℕ) : join b x y%b=x := by simp [join,Nat.mod_eq_of_lt hx]
theorem high {b x : ℕ} (hx : x<b) (y : ℕ) : join b x y/b=y := by
  simp [join,Nat.add_mul_div_left _ _ (by omega : 0<b),Nat.div_eq_of_lt hx]
theorem rejoin (b i : ℕ) : join b (i%b) (i/b)=i := Nat.mod_add_div _ _
theorem join_lt {b t x y : ℕ} (hx : x<b) (hy : y<t) : join b x y<b*t := by
  have h := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hy)
  rw [Nat.mul_succ] at h
  dsimp [join]; omega
theorem div_lt {b t x : ℕ} (hb : 0<b) (hx : x<b*t) : x/b<t :=
  (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [mul_comm] using hx)

def active (J K x : ℕ) := join 2 (x/J%2) (x/J/2/K)
def spectator (J K x : ℕ) := join J (x%J) (x/J/2%K)
def place (J K a s : ℕ) := join J (s%J) (join 2 (a%2) (join K (s/J) (a/2)))

theorem place_parts (J K x : ℕ) (hJ : 0<J) (_hK : 0<K) : place J K (active J K x) (spectator J K x)=x := by
  simp only [place,active,spectator,low (Nat.mod_lt x hJ),high (Nat.mod_lt x hJ),
    low (Nat.mod_lt _ (by decide : 0<2)),high (Nat.mod_lt _ (by decide : 0<2)),rejoin]

theorem parts_place (J K a s : ℕ) (hJ : 0<J) (hs : s<J*K) :
    active J K (place J K a s)=a ∧ spectator J K (place J K a s)=s := by
  simp only [active,spectator,place,high (Nat.mod_lt _ hJ),low (Nat.mod_lt _ hJ),
    low (Nat.mod_lt _ (by decide : 0<2)),high (Nat.mod_lt _ (by decide : 0<2)),
    high (div_lt hJ hs),low (div_lt hJ hs),rejoin,and_self]

structure Shape where
  chart : Layout
  lowBits : ℕ
  highBits : ℕ
  destination : Bool

namespace Shape

def J (s : Shape) := 2^s.lowBits
def K (s : Shape) := 2^s.highBits
def T (s : Shape) := 2^(s.chart.h+s.chart.r+s.chart.tailBits)
def span (s : Shape) := s.J*(2*(s.K*s.T))
def V (s : Shape) := s.span*s.span
def complement (s : Shape) := 2*(s.chart.R*2^s.chart.tailBits)
theorem Ntwo (s : Shape) : s.chart.N=2*s.T := by dsimp [Layout.N,Layout.d,T]; rw [pow_succ,mul_comm]
theorem Nsplit (s : Shape) : s.chart.N=s.chart.F*s.complement := by rw [Layout.size_formula]; dsimp [complement]; ring
theorem positive (s : Shape) : 0<s.J ∧ 0<s.K ∧ 0<s.T ∧ 0<s.span ∧ 0<s.complement := by
  dsimp [span,complement,J,K,T,Layout.R]
  exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity⟩

theorem parts_bounds (s : Shape) {x : ℕ} (hx : x<s.span) :
    active s.J s.K x<s.chart.N ∧ spectator s.J s.K x<s.J*s.K := by
  obtain ⟨hJ,hK,_,_,_⟩ := s.positive
  have h1 := div_lt hJ hx
  have h2 := div_lt (by decide : 0<2) h1
  exact ⟨s.Ntwo ▸ join_lt (Nat.mod_lt _ (by decide)) (div_lt hK h2),join_lt (Nat.mod_lt _ hJ) (Nat.mod_lt _ hK)⟩

theorem place_bound (s : Shape) {a g : ℕ} (ha : a<s.chart.N) (hg : g<s.J*s.K) :
    place s.J s.K a g<s.span := by
  have hJ := s.positive.1
  exact join_lt (Nat.mod_lt _ hJ) (join_lt (Nat.mod_lt _ (by decide))
    (join_lt (div_lt hJ hg) (div_lt (by decide) (s.Ntwo ▸ ha))))

def rotate (s : Shape) (a : ℕ) := join s.complement (a/s.chart.F) (a%s.chart.F)
theorem rotate_bound (s : Shape) {a : ℕ} (ha : a<s.chart.N) : s.rotate a<s.chart.N := by
  rw [s.Nsplit] at ha ⊢
  rw [mul_comm]
  exact join_lt (div_lt (Nat.two_pow_pos _) ha) (Nat.mod_lt _ (Nat.two_pow_pos _))
theorem rotate_inj (s : Shape) {a b : ℕ} (ha : a<s.chart.N) (hb : b<s.chart.N)
    (he : s.rotate a=s.rotate b) : a=b := by
  rw [s.Nsplit] at ha hb
  have hA : a/s.chart.F<s.complement := div_lt (Nat.two_pow_pos s.chart.h) ha
  have hB : b/s.chart.F<s.complement := div_lt (Nat.two_pow_pos s.chart.h) hb
  have h1 := congrArg (·%s.complement) he
  have h2 := congrArg (·/s.complement) he
  simp only [rotate,low hA,low hB] at h1
  simp only [rotate,high hA,high hB] at h2
  rw [←rejoin s.chart.F a,h1,h2,rejoin]

def atHalf (s : Shape) (x : ℕ) := s.chart.cells.look (active s.J s.K x) (0,0)

def digit (s : Shape) (i : ℕ) : ℕ×ℕ :=
  let x := i%s.span
  let y := i/s.span
  let a := s.atHalf x
  let b := s.atHalf y
  let u := if s.destination then s.rotate b.1 else a.1
  let v := if s.destination then s.rotate a.1 else b.1
  (join s.span (place s.J s.K u (spectator s.J s.K x)) (place s.J s.K v (spectator s.J s.K y)),
    (a.2+b.2+(x/s.J%2)*(y/s.J%2))%2)

def digits (s : Shape) := Tape.tab s.V s.digit
def table (s : Shape) (f : ℕ) := liftColumns s.digits f

theorem half_bound (s : Shape) (hv : s.chart.Valid) {x : ℕ} (hx : x<s.span) :
    (s.atHalf x).1<s.chart.N := (s.chart.cells_bounded hv _ (s.parts_bounds hx).1).1

theorem digits_bounded (s : Shape) (hv : s.chart.Valid) : bounded s.digits := by
  intro i hi
  change i<s.span*s.span at hi
  have hB := s.positive.2.2.2.1
  have hx := Nat.mod_lt i hB
  have hy := div_lt hB hi
  have ha := s.half_bound hv hx
  have hb := s.half_bound hv hy
  have sa := (s.parts_bounds hx).2
  have sb := (s.parts_bounds hy).2
  simp only [digits,Tape.look_tab,show i<s.V from hi,ite_true,Tape.len_tab,digit]
  refine ⟨join_lt (s.place_bound ?_ sa) (s.place_bound ?_ sb),Nat.mod_lt _ (by decide)⟩ <;>
    split <;> first | assumption | exact s.rotate_bound (by assumption)

theorem recover_half (s : Shape) (hv : s.chart.Valid) {x y : ℕ} (hx : x<s.span) (hy : y<s.span)
    (ha : (s.atHalf x).1=(s.atHalf y).1) (hs : spectator s.J s.K x=spectator s.J s.K y) : x=y := by
  have hA := s.chart.cells_injective hv _ (s.parts_bounds hx).1 _ (s.parts_bounds hy).1 ha
  have hJ := s.positive.1
  have hK := s.positive.2.1
  rw [←place_parts s.J s.K x hJ hK,hA,hs,place_parts _ _ _ hJ hK]

theorem compare_places (s : Shape) {a b x y : ℕ} (hx : x<s.span) (hy : y<s.span)
    (he : place s.J s.K a (spectator s.J s.K x)=place s.J s.K b (spectator s.J s.K y)) :
    a=b ∧ spectator s.J s.K x=spectator s.J s.K y := by
  have h1 := congrArg (active s.J s.K) he
  have h2 := congrArg (spectator s.J s.K) he
  have hA := parts_place s.J s.K a _ s.positive.1 (s.parts_bounds hx).2
  have hB := parts_place s.J s.K b _ s.positive.1 (s.parts_bounds hy).2
  exact ⟨hA.1.symm.trans (h1.trans hB.1),hA.2.symm.trans (h2.trans hB.2)⟩

theorem digits_injective (s : Shape) (hv : s.chart.Valid) : injectiveAddress s.digits := by
  intro i hi j hj he
  change i<s.span*s.span at hi
  change j<s.span*s.span at hj
  have hB := s.positive.2.2.2.1
  let x := i%s.span
  let y := i/s.span
  let z := j%s.span
  let w := j/s.span
  have hx : x<s.span := Nat.mod_lt _ hB
  have hy : y<s.span := div_lt hB hi
  have hz : z<s.span := Nat.mod_lt _ hB
  have hw : w<s.span := div_lt hB hj
  have ha := s.half_bound hv hx
  have hb := s.half_bound hv hy
  have hc := s.half_bound hv hz
  have hd := s.half_bound hv hw
  let u (x y : ℕ) := if s.destination then s.rotate (s.atHalf y).1 else (s.atHalf x).1
  have hu {x y : ℕ} (hx : x<s.span) (hy : y<s.span) : u x y<s.chart.N := by
    dsimp [u]; split <;> first | exact s.half_bound hv hx | exact s.rotate_bound (s.half_bound hv hy)
  simp only [digits,Tape.look_tab,show i<s.V from hi,show j<s.V from hj,ite_true] at he
  change join s.span (place _ _ (u x y) (spectator _ _ x)) (place _ _ (u y x) (spectator _ _ y)) =
    join s.span (place _ _ (u z w) (spectator _ _ z)) (place _ _ (u w z) (spectator _ _ w)) at he
  have h1 := congrArg (·%s.span) he
  have h2 := congrArg (·/s.span) he
  have hlo := s.place_bound (hu hx hy) (s.parts_bounds hx).2
  have hro := s.place_bound (hu hz hw) (s.parts_bounds hz).2
  simp only [low hlo,low hro] at h1
  simp only [high hlo,high hro] at h2
  obtain ⟨e1,t1⟩ := s.compare_places hx hz h1
  obtain ⟨e2,t2⟩ := s.compare_places hy hw h2
  have e : x=z ∧ y=w := by
    cases hh : s.destination <;> simp only [u,hh,Bool.false_eq_true,ite_false,ite_true] at e1 e2
    · exact ⟨s.recover_half hv hx hz e1 t1,s.recover_half hv hy hw e2 t2⟩
    · exact ⟨s.recover_half hv hx hz (s.rotate_inj ha hc e2) t1,s.recover_half hv hy hw (s.rotate_inj hb hd e1) t2⟩
  exact (rejoin s.span i).symm.trans ((congrArg₂ (join s.span) e.1 e.2).trans (rejoin s.span j))

end Shape

abbrev Gauge := a Cell
abbrev Geom := p (p w w) (p (p w w) (p w w))
abbrev Prepared := p Geom Gauge
abbrev Row := p Prepared w
abbrev Half := p (p w w) Cell
abbrev Ends := p Geom (p Half Half)
abbrev PlaceArgs := p (p w w) (p w w)
abbrev Source := p Geom LinearPhysicalChartsRAM.Words
abbrev Input := p Source w

def Shape.words (s : Shape) : Geom.T := ((s.J,s.K),(s.span,s.chart.F),s.complement,s.destination.toNat)
def fst {s x y : Ty} (f : Prog false s (p x y)) := f.comp (.atom .fst)
def snd {s x y : Ty} (f : Prog false s (p x y)) := f.comp (.atom .snd)
def op {s : Ty} (f : NOp) (x y : Prog false s w) := (x.fork y).comp (.atom (.int f))
def get {s t : Ty} (v : Prog false s (a t)) (i : Prog false s w) := (v.fork i).comp (.atom .look)
def joinP {s : Ty} (b x y : Prog false s w) := op .add x (op .mul b y)
def two {s : Ty} : Prog false s w := .atom (.lit 2)
theorem pair {s t u : Ty} {f : Prog false s t} {g : Prog false s u} {x : s.T} {y : t.T} {z : u.T}
    {A B P : ℕ} (hf : (run f x).OK y A P) (hg : (run g x).OK z B P) :
    (run (f.fork g) x).OK (y,z) (A+(B+1)) P := hf.pass (hg.pass (Bill.one_ok _ _))
theorem seq {s t u : Ty} {f : Prog false s t} {g : Prog false t u} {x : s.T} {y : t.T} {z : u.T}
    {A B P : ℕ} (hf : (run f x).OK y A P) (hg : (run g y).OK z B P) :
    (run (f.comp g) x).OK z (A+B+1) P := (hf.pass hg).pay (Nat.zero_le P)

def geom : Prog false Row Geom := fst (.atom .fst)
def J : Prog false Row w := fst (fst geom)
def K : Prog false Row w := snd (fst geom)
def group : Prog false Row w := op .div (.atom .snd) J
def headBit : Prog false Row w := op .mod group two
def upper : Prog false Row w := op .div group two
def activeP : Prog false Row w := joinP two headBit (op .div upper K)
def spectatorP : Prog false Row w := joinP J (op .mod (.atom .snd) J) (op .mod upper K)
def half : Prog false Row Half := (spectatorP.fork headBit).fork (get (snd (.atom .fst)) activeP)

def halfSpec (s : Shape) (x : ℕ) : Half.T := ((spectator s.J s.K x,x/s.J%2),s.atHalf x)

def width {t : Ty} (g : Prog false t Geom) := fst (fst (snd g))
def leftArg : Prog false Row Row := Code.fork (.atom .fst) (op .mod (.atom .snd) (width geom))
def rightArg : Prog false Row Row := Code.fork (.atom .fst) (op .div (.atom .snd) (width geom))
def ends : Prog false Row Ends := geom.fork ((leftArg.comp half).fork (rightArg.comp half))
def placeP : Prog false PlaceArgs w :=
  let j := fst (.atom .fst)
  let k := snd (.atom .fst)
  let a := fst (.atom .snd)
  let s := snd (.atom .snd)
  joinP j (op .mod s j) (joinP two (op .mod a two) (joinP k (op .div s j) (op .div a two)))
def here : Prog false Ends Half := fst (.atom .snd)
def there : Prog false Ends Half := snd (.atom .snd)
def oriented (x y : Prog false Ends Half) : Prog false Ends w :=
  let g : Prog false Ends Geom := .atom .fst
  let f := snd (fst (snd g))
  let c := fst (snd (snd g))
  let a := fst (snd y)
  .ifz (snd (snd (snd g))) (fst (snd x)) (joinP c (op .div a f) (op .mod a f))
def placeEnd (x y : Prog false Ends Half) : Prog false Ends w :=
  ((fst (.atom .fst)).fork ((oriented x y).fork (fst (fst x)))).comp placeP
def swapEnds : Prog false Ends Ends := Code.fork (.atom .fst) (there.fork here)
def targetArgs : Prog false Ends (p w Cell) := (width (.atom .fst)).fork ((placeEnd here there).fork (swapEnds.comp (placeEnd here there)))
def target : Prog false Ends w := targetArgs.comp (joinP (.atom .fst) (fst (.atom .snd)) (snd (.atom .snd)))
def sign : Prog false Ends w := op .mod (op .add (op .add (snd (snd here)) (snd (snd there)))
  (op .mul (snd (fst here)) (snd (fst there)))) two
def cell : Prog false Row Cell := ends.comp (target.fork sign)
def volume : Prog false Prepared w := op .mul (width (.atom .fst)) (width (.atom .fst))
def build : Prog false Prepared Gauge := .tab volume cell
def setup : Prog false Source Prepared := Code.fork (.atom .fst) (.comp (.atom .snd) LinearPhysicalChartsRAM.compileHalf)

/-- Compile the signed one-column route, including both spectators and both endpoint phases. -/
def compileDigit : Prog false Source Gauge := setup.comp build
/-- Lift a generated one-column chart in the runtime's physical digit order. -/
def compile : Prog false Input Gauge := (Code.fork (.comp (.atom .fst) compileDigit) (.atom .snd)).comp AdaptiveSignedRoutingRAM.columns

theorem half_ok (s : Shape) (x P : ℕ) (hx : x<s.span) (hc : s.V+s.chart.N+4≤P) :
    (run half ((s.words,s.chart.cells),x)).OK (halfSpec s x) 155 P := by
  obtain ⟨hJ,hK,hT,hB,_⟩ := s.positive
  have hL := Nat.le_mul_of_pos_right s.span hB
  change s.span ≤ s.V at hL
  have hab := s.parts_bounds hx
  have hpass : s.J*s.K ≤ s.span := by dsimp [Shape.span]; nlinarith [Nat.mul_le_mul_left s.J (Nat.le_mul_of_pos_right s.K hT)]
  have h1 : x/s.J ≤ x := Nat.div_le_self _ _
  have h2 : x/s.J/2 ≤ x/s.J := Nat.div_le_self _ _
  have h3 : x/s.J/2/s.K ≤ x/s.J/2 := Nat.div_le_self _ _
  have ha := hab.1
  have hs := hab.2
  dsimp [active,spectator,join] at ha hs
  have hKspan : s.K ≤ s.J*s.K := Nat.le_mul_of_pos_left _ hJ
  have h4 := Nat.mod_lt (x/s.J/2) hK
  have h5 := Nat.mod_lt x hJ
  refine ⟨rfl,?_,?_,?_⟩ <;> simp only [half,activeP,spectatorP,headBit,group,upper,J,K,geom,joinP,op,two,get,fst,snd,
    Shape.words,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word,max_le_iff,and_true] <;> omega

theorem place_ok (s : Shape) (a g P : ℕ) (ha : a<s.chart.N) (hg : g<s.J*s.K) (hc : s.span+4≤P) :
    (run placeP ((s.J,s.K),a,g)).OK (place s.J s.K a g) 80 P := by
  obtain ⟨hJ,hK,hT,hB,_⟩ := s.positive
  have hout := s.place_bound ha hg
  have ha' : a/2<s.T := div_lt (by decide) (s.Ntwo ▸ ha)
  have hg' := div_lt hJ hg
  have hu := join_lt hg' ha'
  have hv := join_lt (Nat.mod_lt a (by decide : 0<2)) hu
  have hupper : s.K*s.T ≤ s.span := by dsimp [Shape.span]; nlinarith [Nat.le_mul_of_pos_left (2*(s.K*s.T)) hJ]
  have hinter : 2*(s.K*s.T) ≤ s.span := Nat.le_mul_of_pos_left _ hJ
  have hTle : s.T ≤ s.K*s.T := Nat.le_mul_of_pos_left _ hK
  have hca := Nat.mul_le_mul_left s.K ha'.le
  dsimp [place,join] at hout hu hv
  have h1 := Nat.mod_lt g hJ
  have h2 := Nat.mod_lt a (by decide : 0<2)
  refine ⟨rfl,?_,?_,?_⟩ <;> simp only [placeP,fst,snd,two,joinP,op,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word,max_le_iff,and_true] <;> omega


def selected (s : Shape) (x y : ℕ) :=
  if s.destination then s.rotate (s.atHalf y).1 else (s.atHalf x).1

theorem selected_bound (s : Shape) (hv : s.chart.Valid) {x y : ℕ} (hx : x<s.span) (hy : y<s.span) :
    selected s x y<s.chart.N := by
  dsimp [selected]; split <;> first | exact s.half_bound hv hx | exact s.rotate_bound (s.half_bound hv hy)

theorem placed_ok (s : Shape) (hv : s.chart.Valid) (x y P : ℕ) (hx : x<s.span) (hy : y<s.span)
    (hc : s.span+s.chart.N+4≤P) :
    (run (placeEnd here there) (s.words,halfSpec s x,halfSpec s y)).OK
      (place s.J s.K (selected s x y) (spectator s.J s.K x)) 205 P := by
  let u : Ends.T := (s.words,halfSpec s x,halfSpec s y)
  have hg := (s.parts_bounds hx).2
  have ha := s.half_bound hv hx
  have hb := s.half_bound hv hy
  have hs := selected_bound s hv hx hy
  have hr := s.rotate_bound hb
  have hF : 0<s.chart.F := Nat.two_pow_pos _
  have hC := s.positive.2.2.2.2
  have hf : (s.atHalf y).1%s.chart.F<s.chart.N :=
    (Nat.mod_lt _ hF).trans_le (s.Nsplit ▸ Nat.le_mul_of_pos_right _ hC)
  have hdiv := Nat.div_le_self (s.atHalf y).1 s.chart.F
  dsimp only [Shape.rotate,join] at hr
  have ho : (run (oriented here there) u).OK (selected s x y) 85 P := by
    cases hh : s.destination <;> refine ⟨?_,?_,?_,?_⟩ <;>
      simp [u,here,there,oriented,selected,hh,halfSpec,Shape.words,joinP,join,Shape.rotate,op,fst,snd,
        Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word]
    omega
  have hgeom : (run (fst (.atom .fst) : Prog false Ends (p w w)) u).OK (s.J,s.K) 3 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have hspec : (run (fst (fst here)) u).OK (spectator s.J s.K x) 9 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [here,fst,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have h := seq (pair hgeom (pair ho hspec)) (place_ok s _ _ _ hs hg (by omega))
  exact h.mono (by omega) le_rfl

theorem out_ok (s : Shape) (hv : s.chart.Valid) (x y P : ℕ) (hx : x<s.span) (hy : y<s.span)
    (hc : s.V+s.chart.N+4≤P) :
    let a := s.atHalf x
    let b := s.atHalf y
    (run (target.fork sign) (s.words,halfSpec s x,halfSpec s y)).OK
      (join s.span (place s.J s.K (selected s x y) (spectator s.J s.K x))
        (place s.J s.K (selected s y x) (spectator s.J s.K y)),
        (a.2+b.2+(x/s.J%2)*(y/s.J%2))%2) 550 P := by
  intro a b
  let u : Ends.T := (s.words,halfSpec s x,halfSpec s y)
  have hB := s.positive.2.2.2.1
  have hL : s.span ≤ s.V := Nat.le_mul_of_pos_right _ hB
  have hp := placed_ok s hv x y P hx hy (by omega)
  have hq := placed_ok s hv y x P hy hx (by omega)
  have hswap : (run swapEnds u).OK (s.words,halfSpec s y,halfSpec s x) 12 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [swapEnds,here,there,fst,snd,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have hsize : (run (width (.atom .fst) : Prog false Ends w) u).OK s.span 9 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [width,fst,snd,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  let X := place s.J s.K (selected s x y) (spectator s.J s.K x)
  let Y := place s.J s.K (selected s y x) (spectator s.J s.K y)
  have hX := s.place_bound (selected_bound s hv hx hy) (s.parts_bounds hx).2
  have hY := s.place_bound (selected_bound s hv hy hx) (s.parts_bounds hy).2
  have hT : join s.span X Y<s.V := join_lt hX hY
  dsimp only [join] at hT
  have hj : (run (joinP (.atom .fst) (fst (.atom .snd)) (snd (.atom .snd)) : Prog false (p w Cell) w)
      (s.span,X,Y)).OK (join s.span X Y) 24 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [joinP,op,fst,snd,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word]
    omega
  have htarget := seq (pair hsize (pair hp (seq hswap hq))) hj
  have hsA := (s.chart.cells_bounded hv _ (s.parts_bounds hx).1).2
  change (s.atHalf x).2<2 at hsA
  have hsB := (s.chart.cells_bounded hv _ (s.parts_bounds hy).1).2
  change (s.atHalf y).2<2 at hsB
  have hprod : (x/s.J%2)*(y/s.J%2)≤1 := by
    exact (Nat.mul_le_mul (show x/s.J%2≤1 by omega) (show y/s.J%2≤1 by omega)).trans_eq (by decide)
  have hsign : (run sign u).OK ((a.2+b.2+(x/s.J%2)*(y/s.J%2))%2) 60 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [sign,two,halfSpec,op,fst,snd,here,there,u,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word]
    omega
  exact (pair htarget hsign).mono (by omega) le_rfl

theorem cell_ok (s : Shape) (hv : s.chart.Valid) (i P : ℕ) (hi : i<s.V) (hc : s.V+s.chart.N+4≤P) :
    (run cell ((s.words,s.chart.cells),i)).OK (s.digit i) 950 P := by
  let u : Row.T := ((s.words,s.chart.cells),i)
  have hB := s.positive.2.2.2.1
  have hx := Nat.mod_lt i hB
  have hy := div_lt hB hi
  have hL : s.span ≤ s.V := Nat.le_mul_of_pos_right _ hB
  have hl : (run leftArg u).OK ((s.words,s.chart.cells),i%s.span) 22 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [leftArg,width,geom,op,fst,snd,u,Shape.words,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word]
    omega
  have hr : (run rightArg u).OK ((s.words,s.chart.cells),i/s.span) 22 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [rightArg,width,geom,op,fst,snd,u,Shape.words,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word]
    omega
  have hg : (run geom u).OK s.words 3 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [geom,fst,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have he := pair hg (pair (seq hl (half_ok s _ _ hx hc)) (seq hr (half_ok s _ _ hy hc)))
  exact (seq he (out_ok s hv _ _ P hx hy hc)).mono (by omega) le_rfl

def Shape.digitPeak (s : Shape) := s.chart.peak+s.V+s.chart.N+10
def Shape.digitWork (s : Shape) := s.chart.work+1000*(s.V+1)

/-- The cost of the two-dimensional parity and the packed XOR alignment is
linear in one occupied physical column, including the spectator dimensions. -/
theorem digitWork_le (s : Shape) : s.digitWork≤5000*(s.V+1) := by
  have hJ := s.positive.1
  have hK := s.positive.2.1
  have hN : s.chart.N ≤ s.span := by
    rw [s.Ntwo]; dsimp [Shape.span]
    have ht := Nat.le_mul_of_pos_left s.T hK
    have hj := Nat.le_mul_of_pos_left (2*(s.K*s.T)) hJ
    omega
  have hN2 : s.chart.N*s.chart.N ≤ s.V := Nat.mul_le_mul hN hN
  have hd : s.chart.d ≤ s.chart.N := (Nat.lt_two_pow_self (n:=s.chart.d)).le
  have hn : s.chart.N ≤ s.chart.N*s.chart.N := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hm := Nat.mul_le_mul_right (s.chart.N+1) (Nat.succ_le_succ hd)
  dsimp only [Shape.digitWork,Layout.work]
  nlinarith

theorem compileDigit_ok (s : Shape) (hv : s.chart.Valid) :
    (run compileDigit (s.words,s.chart.words)).OK s.digits s.digitWork s.digitPeak := by
  let P := s.digitPeak
  have hc : s.V+s.chart.N+4≤P := by dsimp [P,Shape.digitPeak]; omega
  have hp := (LinearPhysicalChartsRAM.compileHalf_ok s.chart hv).mono le_rfl
    (show s.chart.peak≤P by dsimp [P,Shape.digitPeak]; omega)
  have hs := pair (f:=(.atom .fst : Prog false Source Geom)) (x:=(s.words,s.chart.words)) (Bill.one_ok s.words P)
    (seq (f:=(.atom .snd)) (Bill.one_ok s.chart.words P) hp)
  have hsize : (run volume (s.words,s.chart.cells)).OK s.V 24 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [volume,width,fst,snd,op,Shape.words,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word]
    change s.V≤P; omega
  have ht := Bill.tab_ok (fun _ => 950) s.V P ((0,0):ℕ×ℕ) (by omega) (fun i hi => cell_ok s hv i P hi hc)
  have hh := seq hs (g:=build) ((hsize.pass ht).pay (t:=1) (Nat.zero_le P))
  exact hh.mono (by simp [Shape.digitWork]; omega) le_rfl

theorem compile_ok (s : Shape) (hv : s.chart.Valid) (f : ℕ) :
    (run compile ((s.words,s.chart.words),f)).OK (s.table f)
      (s.digitWork+600*(s.V^f+1)+10) (s.digitPeak+s.V^f+4) := by
  let P := s.digitPeak+s.V^f+4
  have hd := (compileDigit_ok s hv).mono le_rfl (show s.digitPeak≤P by dsimp [P]; omega)
  have hJ := s.positive.1
  have hK := s.positive.2.1
  have hT := s.positive.2.2.1
  have hB : 2 ≤ s.span := by dsimp [Shape.span]; nlinarith [Nat.le_mul_of_pos_left (2*(s.K*s.T)) hJ, Nat.mul_pos hK hT]
  have hV : 2 ≤ s.digits.len := by change 2 ≤ s.span*s.span; nlinarith
  have hc := (AdaptiveSignedRoutingRAM.columns_ok s.digits hV (s.digits_bounded hv) f).mono le_rfl
    (show s.digits.len^f+4≤P by change s.V^f+4≤_; dsimp [P]; omega)
  have hh := seq (pair (seq (f:=(.atom .fst : Prog false Input Source)) (x:=((s.words,s.chart.words),f))
    (Bill.one_ok (s.words,s.chart.words) P) hd) (g:=(.atom .snd)) (Bill.one_ok f P)) hc
  exact hh.mono (by change _+600*(s.V^f+1)+1≤_; omega) le_rfl

theorem table_permutation (s : Shape) (hv : s.chart.Valid) (f : ℕ) : bounded (s.table f) ∧ injectiveAddress (s.table f) := by
  have hV : 0<s.digits.len := Nat.mul_pos s.positive.2.2.2.1 s.positive.2.2.2.1
  exact ⟨AdaptiveSignedRoutingRAM.liftColumns_bounded _ hV (s.digits_bounded hv) _,
    AdaptiveSignedRoutingRAM.liftColumns_injective _ hV (s.digits_bounded hv) (s.digits_injective hv) _⟩

/-- The occupied active address of either physical half. -/
theorem active_lt (s : Shape) {x : ℕ} (hx : x<s.span) : active s.J s.K x<s.chart.N := (s.parts_bounds hx).1

/-- Read one physical row of the actual compiler, exposing both signed half
alignments and the additional head chirp. -/
theorem compileDigit_at (s : Shape) (hv : s.chart.Valid) {x y : ℕ} (hx : x<s.span) (hy : y<s.span) :
    let l := s.chart
    let a := LinearPhysicalChartsRAM.align l.F l.R l.endpoint l.covector (active s.J s.K x)
    let b := LinearPhysicalChartsRAM.align l.F l.R l.endpoint l.covector (active s.J s.K y)
    let u := if s.destination then s.rotate b.1 else a.1
    let v := if s.destination then s.rotate a.1 else b.1
    (run compileDigit (s.words,s.chart.words)).val.look (join s.span x y) (0,0) =
      (join s.span (place s.J s.K u (spectator s.J s.K x)) (place s.J s.K v (spectator s.J s.K y)),
        (a.2+b.2+(x/s.J%2)*(y/s.J%2))%2) := by
  rw [(compileDigit_ok s hv).result]
  simp only [Shape.digits,Tape.look_tab,if_pos (show join s.span x y<s.V from join_lt hx hy),
    Shape.digit,high hx,low hx,Shape.atHalf,Layout.cells,if_pos (active_lt s hx),if_pos (active_lt s hy)]

end
end AdaptiveDFT.LinearPhysicalRouteRAM


