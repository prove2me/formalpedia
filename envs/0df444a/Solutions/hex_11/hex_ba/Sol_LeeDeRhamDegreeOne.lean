-- Prove2me | solution 1 for LeeDeRhamDegreeOne
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T20:19:23.051841+00:00
-- url     : https://prove2.me/submissions/e9356afa-1fd8-491e-b4e6-1b593814221c

import Definitions.hex_e9.hex_cc.Def_LeeFormsOne

noncomputable section
open Filter Set Topology
open scoped unitInterval ContDiff Manifold
namespace LeeDeRham.Manifold
variable {M : Type*} [TopologicalSpace M]
theorem relation (F : Face M) : cls (F.row 0) + cls (F.col 1) = cls F.diag := by
  have he : (SB M).mkQ (faceBoundary F) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨F,rfl⟩)
  rwa [faceBoundary,map_sub,map_add,sub_eq_zero] at he

theorem square (F : Face M) :
    cls (F.row 0) + cls (F.col 1) = cls (F.col 0) + cls (F.row 1) :=
  (relation F).trans (relation (⟨F.f ∘ Prod.swap, F.cont.comp continuous_swap⟩ : Face M)).symm

theorem constant_zero (x : M) :
    cls (⟨fun _ => x, continuous_const⟩ : Arc M) = 0 := by
  let F : Face M := ⟨fun _ => x, continuous_const⟩
  exact add_left_cancel ((relation F).trans (add_zero _).symm)

theorem cls_eq {p q : Arc M} (h : ∀ t, p.f t = q.f t) : cls p = cls q := by
  cases p
  cases q
  congr 2
  exact funext h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
open AffineMap
def mix (x y : E) (t : I) := lineMap x y (t : ℝ)
@[simp] theorem mix0 (x y : E) : mix x y 0 = x := by simp [mix]
@[simp] theorem mix1 (x y : E) : mix x y 1 = y := by simp [mix]
@[simp] theorem mix_same (x : E) (t : I) : mix x x t = x := by simp [mix]

theorem mix_mem {V : Set E} (cv : Convex ℝ V) {x y : E} (hx : x ∈ V) (hy : y ∈ V)
    (t : I) : mix x y t ∈ V := cv.segment_subset hx hy (lineMap_mem_segment ℝ x y t.property)

def interp (a b t : I) : I :=
  ⟨mix a.val b.val t, mix_mem (convex_Icc _ _) a.property b.property t⟩
@[simp] theorem interp0 (a b : I) : interp a b 0 = a := Subtype.ext (mix0 _ _)
@[simp] theorem interp1 (a b : I) : interp a b 1 = b := Subtype.ext (mix1 _ _)
@[simp] theorem interp_same (a t : I) : interp a a t = a := Subtype.ext (mix_same _ _)
@[simp] theorem interp_unit (t : I) : interp 0 1 t = t := by
  apply Subtype.ext
  simp [interp,mix,lineMap_apply_module]

def piece (p : Arc M) (a b : I) : Arc M :=
  ⟨fun t => p.f (interp a b t), p.cont.comp (f := fun t => interp a b t) (by
    simp only [interp,mix,lineMap_apply_module]; fun_prop)⟩

theorem piece_add (p : Arc M) (a b c : I) :
    cls (piece p a b) + cls (piece p b c) = cls (piece p a c) := by
  let F : Face M := ⟨fun z => p.f (interp (interp a b z.1) (interp a c z.1) z.2),
    p.cont.comp (f := fun z : I × I => interp (interp a b z.1) (interp a c z.1) z.2) (by simp only [interp,mix,lineMap_apply_module]; fun_prop)⟩
  have e0 : cls (F.row 0) = cls (piece p a b) := cls_eq fun t => by simp [F,Face.row,piece]
  have e1 : cls (F.row 1) = cls (piece p a c) := cls_eq fun t => by simp [F,Face.row,piece]
  have e2 : cls (F.col 1) = cls (piece p b c) := cls_eq fun t => by simp [F,Face.col,piece]
  have e3 : cls (F.col 0) = 0 := by
    rw [← constant_zero (p.f a)]
    exact cls_eq fun t => by simp [F,Face.col]
  simpa only [e0,e1,e2,e3,zero_add] using square F

def cob (g : M → ℝ) : Cochain M := (Finsupp.lift ℝ ℝ M g).comp (endQ M)
theorem cob_eval (g : M → ℝ) (p : Arc M) : cob g (cls p) = g (p.f 1) - g (p.f 0) := by
  change Finsupp.lift ℝ ℝ M g (ends M (gen p)) = _
  have he : ends M (gen p) = Finsupp.single (p.f 1) 1 - Finsupp.single (p.f 0) 1 := by
    simp [ends,gen]
  rw [he,map_sub]
  simp

theorem cob_zero (g : M → ℝ) : restrict M (cob g) = 0 := by
  apply LinearMap.ext
  intro c
  change Finsupp.lift ℝ ℝ M g (endQ M c.val) = 0
  rw [show endQ M c.val = 0 from c.property,map_zero]

theorem cochain_ext {A B : Cochain M} (h : ∀ p, A (cls p) = B (cls p)) : A = B := by
  have he : A.comp (SB M).mkQ = B.comp (SB M).mkQ := by
    apply Finsupp.lhom_ext'
    intro p
    apply LinearMap.ext_ring
    exact h p
  apply LinearMap.ext
  intro z
  obtain ⟨c,rfl⟩ := (SB M).mkQ_surjective z
  exact LinearMap.congr_fun he c

theorem cob_of_zero {L : Cochain M} (h : restrict M L = 0) : ∃ g, L = cob g := by
  let d := endQ M
  have hk : LinearMap.ker d ≤ LinearMap.ker L := fun c hc =>
    LinearMap.congr_fun h ⟨c,hc⟩
  let q := (LinearMap.ker d).liftQ L hk
  let a := d.quotKerEquivRange
  obtain ⟨g, hg⟩ := (q.comp a.symm.toLinearMap).exists_extend
  have aux (c) : g (d c) = L c := by
    have he := LinearMap.congr_fun hg (a (Submodule.Quotient.mk c))
    change g (a (Submodule.Quotient.mk c)).val = q (a.symm (a _)) at he
    rw [a.symm_apply_apply] at he
    exact he
  refine ⟨fun x => g (Finsupp.single x 1), cochain_ext fun p => ?_⟩
  rw [cob_eval, ← aux, ← map_sub]
  congr 1
  change ends M (gen p) = _
  simp [ends,gen]

theorem local_ext {A B : Cochain M}
    (h : ∀ x : M, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      ∀ p : Arc M, (∀ t, p.f t ∈ V) → A (cls p) = B (cls p)) : A = B := by
  choose V op mem he using h
  apply cochain_ext
  intro p
  obtain ⟨t,h0,ht,⟨n,hn⟩,hs⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => p.f ⁻¹' V i) (fun i => (op i).preimage p.cont)
    (fun s _ => mem_iUnion.mpr ⟨p.f s,mem _⟩)
  have aux (j : ℕ) : A (cls (piece p 0 (t j))) = B (cls (piece p 0 (t j))) := by
    induction j with
    | zero =>
      rw [h0]
      exact he (p.f 0) _ (fun s => by simpa [piece] using mem (p.f 0))
    | succ j ih =>
      obtain ⟨i,hi⟩ := hs j
      rw [← piece_add p 0 (t j) (t (j+1)),map_add,map_add,ih]
      congr 1
      apply he i
      intro s
      have le := ht (Nat.le_succ j)
      exact hi (show interp (t j) (t (j+1)) s ∈ Icc (t j) (t (j+1)) from
        mix_mem (convex_Icc (t j : ℝ) (t (j+1) : ℝ)) (left_mem_Icc.mpr le)
          (right_mem_Icc.mpr le) s)
  have hh := aux n
  rw [hn n le_rfl, show cls (piece p 0 1) = cls p from cls_eq fun s => by simp [piece]] at hh
  exact hh
end LeeDeRham.Manifold
end

noncomputable section
open Filter Set Topology
open scoped unitInterval ContDiff Manifold
namespace LeeDeRham.Manifold
variable {M : Type*} [TopologicalSpace M]

/-- Local potentials whose increments agree along paths on overlaps. -/
structure Potentials (M : Type*) [TopologicalSpace M] where
  V : M → Set M
  op : ∀ i, IsOpen (V i)
  mem : ∀ i, i ∈ V i
  f : M → M → ℝ
  agree : ∀ (i j : M) (p : Arc M) (a b : I), a ≤ b →
    MapsTo p.f (Icc a b) (V i) → MapsTo p.f (Icc a b) (V j) →
    f i (p.f b) - f i (p.f a) = f j (p.f b) - f j (p.f a)

namespace Potentials
variable (A : Potentials M)
def Tracks (p : Arc M) (t : I) (g : I → ℝ) :=
  ∀ a b : I, a ≤ b → b ≤ t → ∀ i, MapsTo p.f (Icc a b) (A.V i) →
    g b - g a = A.f i (p.f b) - A.f i (p.f a)

theorem extend_track {p : Arc M} {t u : I} {g : I → ℝ} (h : A.Tracks p t g)
    (_htu : t ≤ u) (j : M) (hm : MapsTo p.f (Icc t u) (A.V j)) :
    ∃ k, A.Tracks p u k := by
  let k := fun s => if s ≤ t then g s else g t + (A.f j (p.f s) - A.f j (p.f t))
  have kl {s} (hs : s ≤ t) : k s = g s := if_pos hs
  have kr {s} (hs : t ≤ s) : k s = g t + (A.f j (p.f s) - A.f j (p.f t)) := by
    rcases hs.eq_or_lt with rfl | lt
    · rw [kl le_rfl,sub_self,add_zero]
    · exact if_neg lt.not_ge
  refine ⟨k, fun a b hab hbu i hi => ?_⟩
  rcases le_total b t with bt | tb
  · rw [kl bt, kl (hab.trans bt)]
    exact h a b hab bt i hi
  rw [kr tb]
  rcases le_total a t with at' | ta
  · rw [kl at', A.agree j i p t b tb (hm.mono_left (Icc_subset_Icc le_rfl hbu))
      (hi.mono_left (Icc_subset_Icc at' le_rfl))]
    linarith [h a t at' le_rfl i (hi.mono_left (Icc_subset_Icc le_rfl tb))]
  · rw [kr ta, A.agree i j p a b hab hi (hm.mono_left (Icc_subset_Icc ta hbu))]
    abel

theorem track_exists (p : Arc M) : ∃ g, A.Tracks p 1 g := by
  obtain ⟨t,h0,ht,⟨n,hn⟩,h⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => p.f ⁻¹' A.V i) (fun i => (A.op i).preimage p.cont)
    (fun s _ => mem_iUnion.mpr ⟨p.f s,A.mem _⟩)
  rw [← hn n le_rfl]
  clear hn
  induction n with
  | zero =>
    rw [h0]
    refine ⟨fun _ => 0, fun a b hab hb _ _ => ?_⟩
    rw [hab.antisymm (hb.trans (unitInterval.nonneg a)), sub_self, sub_self]
  | succ n ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨i,hi⟩ := h n
    exact A.extend_track hg (ht (Nat.le_succ n)) i hi

def track (p : Arc M) := (A.track_exists p).choose
theorem step (p : Arc M) {a b : I} (hab : a ≤ b) (i : M)
    (h : MapsTo p.f (Icc a b) (A.V i)) :
    A.track p b - A.track p a = A.f i (p.f b) - A.f i (p.f a) :=
  (A.track_exists p).choose_spec a b hab (unitInterval.le_one b) i h

def travel (p : Arc M) := A.track p 1 - A.track p 0

theorem travel_face (F : Face M) :
    A.travel (F.row 0) + A.travel (F.col 1) = A.travel F.diag := by
  obtain ⟨t,h0,ht,⟨n,hn⟩,h⟩ := exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
    (c := fun i => F.f ⁻¹' A.V i) (fun i => (A.op i).preimage F.cont)
    (fun x _ => mem_iUnion.mpr ⟨F.f x,A.mem _⟩)
  let H := fun i j => track A (F.row (t j)) (t i)
  let V := fun i j => track A (F.col (t i)) (t j)
  let D := fun i => track A F.diag (t i)
  have le (i : ℕ) := ht (Nat.le_succ i)
  have l (i : ℕ) := left_mem_Icc.mpr (le i)
  have u (i : ℕ) := right_mem_Icc.mpr (le i)

  have cell (i j : ℕ) :
      H (i+1) j - H i j + (V (i+1) (j+1) - V (i+1) j) =
        V i (j+1) - V i j + (H (i+1) (j+1) - H i (j+1)) ∧
      (i = j → H (i+1) j - H i j + (V (i+1) (j+1) - V (i+1) j) = D (i+1) - D i) := by
    obtain ⟨k,hk⟩ := h i j
    have row {y} (hy : y ∈ Icc (t j) (t (j+1))) :=
      A.step (F.row y) (le i) k (fun _ hx => hk ⟨hx,hy⟩)
    have col {x} (hx : x ∈ Icc (t i) (t (i+1))) :=
      A.step (F.col x) (le j) k (fun _ hy => hk ⟨hx,hy⟩)
    dsimp only [H,V,D]
    rw [row (l j), col (u i), col (l i), row (u j)]
    constructor
    · dsimp [Face.row,Face.col]
      abel
    · rintro rfl
      rw [A.step F.diag (le i) k (fun _ hx => hk ⟨hx,hx⟩)]
      dsimp [Face.row,Face.col,Face.diag]
      abel
  have strip (i j : ℕ) : H (i+1) 0 - H i 0 + (V (i+1) j - V (i+1) 0) =
      V i j - V i 0 + (H (i+1) j - H i j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e := (cell i j).1
      calc
        _ = (H (i+1) 0 - H i 0 + (V (i+1) j - V (i+1) 0)) +
            (V (i+1) (j+1) - V (i+1) j) := by abel
        _ = (V i j - V i 0) + (H (i+1) j - H i j + (V (i+1) (j+1) - V (i+1) j)) := by
          rw [ih]; abel
        _ = _ := by rw [e]; abel
  have diag (i : ℕ) : H i 0 - H 0 0 + (V i i - V i 0) = D i - D 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e := (cell i i).2 rfl
      calc
        _ = (H i 0 - H 0 0) + (H (i+1) 0 - H i 0 + (V (i+1) i - V (i+1) 0)) +
            (V (i+1) (i+1) - V (i+1) i) := by abel
        _ = (H i 0 - H 0 0 + (V i i - V i 0)) +
            (H (i+1) i - H i i + (V (i+1) (i+1) - V (i+1) i)) := by rw [strip i i]; abel
        _ = _ := by rw [ih, e]; abel
  simpa only [H,V,D,h0,hn n le_rfl,travel] using diag n


def integral : Cochain M :=
  (SB M).liftQ (Finsupp.lift ℝ ℝ _ A.travel) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨F,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,faceBoundary,map_sub,map_add]
    simpa [gen, sub_eq_zero] using A.travel_face F)

theorem integral_eval (i : M) (p : Arc M) (h : ∀ t, p.f t ∈ A.V i) :
    A.integral (cls p) = A.f i (p.f 1) - A.f i (p.f 0) := by
  change Finsupp.lift ℝ ℝ _ A.travel (Finsupp.single p 1) = _
  simpa [travel] using A.step p zero_le_one i (fun t _ => h t)

end Potentials
end LeeDeRham.Manifold
end

noncomputable section
open Filter Set Topology
open scoped unitInterval ContDiff Manifold
namespace LeeDeRham.Manifold
variable {M : Type*} [TopologicalSpace M]

theorem Reads.agree [LocallyPathConnectedSpace M] {L : Cochain M} {V W : Set M}
    {f g : M → ℝ} (hf : Reads L V f) (hg : Reads L W g) {x : M}
    (hv : V ∈ 𝓝 x) (hw : W ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, f y - g y = f x - g x := by
  filter_upwards [pathComponentIn_mem_nhds (inter_mem hv hw)] with y hy
  obtain ⟨p,hp⟩ := hy
  let q : Arc M := ⟨p,p.continuous⟩
  have he := (hf q (fun t => (hp t).1)).symm.trans (hg q (fun t => (hp t).2))
  simp [q] at he
  linarith

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]

include E in
theorem local_reads (L : Cochain M) (x : M) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ∃ f, Reads L V f := by
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source hx)
  let V := e.source ∩ e ⁻¹' Metric.ball (e x) r
  have op : IsOpen V := e.isOpen_inter_preimage Metric.isOpen_ball
  have hmem {y} (hy : y ∈ V) (t : I) : mix (e x) (e y) t ∈ e.target :=
    sub (mix_mem (convex_ball _ _) (Metric.mem_ball_self hr) hy.2 t)
  let ray (y : M) (hy : y ∈ V) : Arc M :=
    ⟨fun t => e.symm (mix (e x) (e y) t), continuous_iff_continuousAt.mpr fun t =>
      (e.continuousAt_symm (hmem hy t)).comp (f := mix (e x) (e y)) (by
        unfold mix; simp only [AffineMap.lineMap_apply_module]; fun_prop)⟩
  classical
  refine ⟨V,op,⟨hx,Metric.mem_ball_self hr⟩,
    fun y => if hy : y ∈ V then L (cls (ray y hy)) else 0, fun p hp => ?_⟩
  let F : Face M := ⟨fun z => e.symm (mix (e x) (e (p.f z.2)) z.1), by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hc : ContinuousAt (fun w : I × I => e (p.f w.2)) z :=
      (e.continuousAt (hp z.2).1).comp (f := fun w : I × I => p.f w.2) (p.cont.comp continuous_snd).continuousAt
    apply (e.continuousAt_symm (hmem (hp z.2) z.1)).comp
      (f := fun w : I × I => mix (e x) (e (p.f w.2)) w.1)
    simp only [mix,AffineMap.lineMap_apply_module]
    exact ((continuousAt_const.sub (continuous_subtype_val.continuousAt.comp
      continuousAt_fst)).smul continuousAt_const).add
      ((continuous_subtype_val.continuousAt.comp continuousAt_fst).smul hc)⟩
  have h0 : cls (F.col 0) = 0 := by
    rw [← constant_zero x]
    exact cls_eq fun t => by simp [F,Face.col,e.left_inv hx]
  have h1 : cls (F.col 1) = cls p :=
    cls_eq fun t => by simp [F,Face.col,e.left_inv (hp t).1]
  have hh := congrArg L (square F)
  rw [h0,h1,zero_add,map_add] at hh
  simp only [dif_pos (hp 1),dif_pos (hp 0)]
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hh)

def Regular (L : Cochain M) : Prop :=
  ∀ x : M, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ∃ f : M → ℝ,
    Reads L V f ∧ ∀ y ∈ V, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f y

variable [IsManifold 𝓘(ℝ, E) ∞ M]

theorem smooth_representative [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    (L : Cochain M) : ∃ g, Regular E (L - cob g) := by
  classical
  let := ChartedSpace.locallyPathConnectedSpace E M
  choose V op mem f h using local_reads E L
  obtain ⟨w, hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ V op
    (fun x _ => mem_iUnion.mpr ⟨x,mem x⟩)
  let g (y : M) := ∑ i ∈ w.finsupport y, w i y * f i y
  refine ⟨g, fun x => ⟨V x,op x,mem x,f x - g,?_,?_⟩⟩
  · intro p hp
    rw [LinearMap.sub_apply,h x p hp,cob_eval,Pi.sub_apply,Pi.sub_apply]
    abel
  intro z hz
  have he (i) (hi : i ∈ w.fintsupport z) :
      ∀ᶠ y in 𝓝 z, f x y - f i y = f x z - f i z :=
    (h x).agree (h i) ((op x).mem_nhds hz)
      ((op i).mem_nhds (hw i ((w.mem_fintsupport_iff z i).mp hi)))
  have hs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => ∑ i ∈ w.fintsupport z, w i y * (f x z - f i z)) z :=
    ContMDiffAt.sum (f := fun i y => w i y * (f x z - f i z))
      fun i _ => ((w i).contMDiff z).mul contMDiffAt_const
  apply hs.congr_of_eventuallyEq
  filter_upwards [w.eventually_fintsupport_subset z,
    (eventually_all_finset (w.fintsupport z)).mpr he] with y hy hdiff
  have hinc := (w.finsupport_subset_fintsupport y).trans hy
  rw [← Finset.sum_subset hinc (f := fun i => w i y * (f x z - f i z)) (by
    intro i _ hi
    have hz' : w i y = 0 := by simpa [Function.mem_support] using hi
    rw [hz', zero_mul])]
  calc
    _ = ∑ i ∈ w.finsupport y, w i y * (f x y - f i y) := by
      simp only [Pi.sub_apply,g,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
        w.sum_finsupport y (mem_univ _),one_mul]
    _ = _ := Finset.sum_congr rfl fun i hi => by rw [hdiff i (hinc hi)]
end LeeDeRham.Manifold
end

noncomputable section
open Filter Set Topology
open scoped unitInterval ContDiff Manifold
namespace LeeDeRham.Manifold
variable {M : Type*} [TopologicalSpace M]
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]

def LocallyExact (a : Form E M) :=
  ∀ x : M, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ∃ f, Primitive E a V f

variable [IsManifold 𝓘(ℝ, E) ∞ M]

theorem flat {f : M → ℝ} {V : Set M} (op : IsOpen V)
    (h : ∀ x ∈ V, Smooth E f x ∧ differential E f x = 0)
    (x : M) (hx : x ∈ V) : ∀ᶠ y in 𝓝 x, f y = f x := by
  let e := chartAt E x
  have he : x ∈ e.source := mem_chart_source E x
  let W := e.target ∩ e.symm ⁻¹' V
  have ow : IsOpen W := e.symm.isOpen_inter_preimage op
  have hw : e x ∈ W := ⟨e.map_source he,show e.symm (e x) ∈ V by rwa [e.left_inv he]⟩
  have hh (z) (hz : z ∈ W) :
      DifferentiableAt ℝ (f ∘ e.symm) z ∧ fderiv ℝ (f ∘ e.symm) z = 0 := by
    have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm z :=
      (contMDiffOn_chart_symm («I» := 𝓘(ℝ, E)) (n := ∞) (x := x)).contMDiffAt
        (e.open_target.mem_nhds hz.1)
    have hf := (h (e.symm z) hz.2).1
    refine ⟨(contMDiffAt_iff_contDiffAt.mp (hf.comp z hc)).differentiableAt (by simp),?_⟩
    rw [← mfderiv_eq_fderiv, mfderiv_comp z (hf.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))]
    have hzero := (h (e.symm z) hz.2).2
    unfold differential at hzero
    rw [hzero]
    rfl
  have o := ow.isOpen_inter_preimage_of_fderiv_eq_zero
    (fun z hz => (hh z hz).1.differentiableWithinAt) (fun z hz => (hh z hz).2) {f x}
  have hm : e x ∈ W ∩ (f ∘ e.symm) ⁻¹' {f x} :=
    ⟨hw, show f (e.symm (e x)) = f x by rw [e.left_inv he]⟩
  filter_upwards [e.open_source.mem_nhds he,
    (e.continuousAt he).preimage_mem_nhds (o.mem_nhds hm)] with y hy hy'
  have eq : f (e.symm (e y)) = f x := hy'.2
  rwa [e.left_inv hy] at eq

theorem increments {a : Form E M} {V W : Set M} {f g : M → ℝ}
    (ov : IsOpen V) (ow : IsOpen W) (hf : Primitive E a V f) (hg : Primitive E a W g)
    (p : Arc M) (s t : I) (st : s ≤ t) (hV : MapsTo p.f (Icc s t) V)
    (hW : MapsTo p.f (Icc s t) W) :
    f (p.f t) - f (p.f s) = g (p.f t) - g (p.f s) := by
  have h (x) (hx : x ∈ V ∩ W) : Smooth E (f - g) x ∧ differential E (f - g) x = 0 := by
    obtain ⟨sf,df⟩ := hf x hx.1
    obtain ⟨sg,dg⟩ := hg x hx.2
    refine ⟨sf.sub sg,?_⟩
    unfold differential at *
    rw [mfderiv_sub (sf.mdifferentiableAt (by simp)) (sg.mdifferentiableAt (by simp)),
      df,dg]
    exact sub_self (a x)
  have hc := (isPreconnected_Icc.image p.f p.cont.continuousOn).induction₂
    (fun x y => (f-g) y = (f-g) x)
    (by
      rintro _ ⟨u,hu,rfl⟩
      exact (flat E (ov.inter ow) h _ ⟨hV hu,hW hu⟩).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ h₁ h₂ => h₂.trans h₁) (fun _ _ _ _ e => e.symm)
    (mem_image_of_mem p.f (left_mem_Icc.mpr st)) (mem_image_of_mem p.f (right_mem_Icc.mpr st))
  simp only [Pi.sub_apply] at hc
  linarith
end LeeDeRham.Manifold
end

noncomputable section
open Filter Set Topology
open scoped unitInterval ContDiff Manifold
namespace LeeDeRham.Manifold
variable {M : Type*} [TopologicalSpace M]
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]

variable [IsManifold 𝓘(ℝ, E) ∞ M]

theorem chart_chain (x y : M) (hy : y ∈ (chartAt E x).source)
    {g : E → ℝ} (hg : ContDiffAt ℝ ∞ g (chartAt E x y)) (v : TangentSpace 𝓘(ℝ, E) y) :
    differential E (g ∘ chartAt E x) y v =
      fderiv ℝ g (chartAt E x y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) y v) := by
  have he := (contMDiffOn_chart («I» := 𝓘(ℝ, E)) (n := ∞) (x := x)).contMDiffAt
    ((chartAt E x).open_source.mem_nhds hy)
  have hc := (contMDiffAt_iff_contDiffAt.mpr hg).mdifferentiableAt (by simp)
  unfold differential
  rw [mfderiv_comp y hc (he.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  rfl

theorem chartClosed_iff (a : Form E M) : ChartClosed E a ↔ LocallyExact E a := by
  constructor
  · intro h x
    let e := chartAt E x
    obtain ⟨V,w,o,cv,m,_,s,d,ha⟩ := h x
    obtain ⟨g,hg⟩ := cv.exists_forall_hasFDerivAt_of_fderiv_symmetric o
      (s.differentiableOn (by simp)) d
    have sg : ContDiffOn ℝ ∞ g V :=
      (contDiffOn_infty_iff_fderiv_of_isOpen o).mpr
        ⟨fun z hz => (hg z hz).differentiableAt.differentiableWithinAt,
         s.congr fun z hz => (hg z hz).fderiv⟩
    refine ⟨e.source ∩ e ⁻¹' V,e.isOpen_inter_preimage o,⟨mem_chart_source E x,m⟩,
      g ∘ e,fun y hy => ?_⟩
    have hs := sg.contDiffAt (o.mem_nhds (show e y ∈ V from hy.2))
    have he := (contMDiffOn_chart («I» := 𝓘(ℝ, E)) (n := ∞) (x := x)).contMDiffAt
      (e.open_source.mem_nhds hy.1)
    refine ⟨(contMDiffAt_iff_contDiffAt.mpr hs).comp y he,?_⟩
    apply ContinuousLinearMap.ext
    intro v
    exact (chart_chain E x y hy.1 hs v).trans (by
      rw [(hg _ hy.2).fderiv]
      exact (ha y hy.1 hy.2 v).symm)
  · intro h x
    obtain ⟨W,ow,m,f,hf⟩ := h x
    let e := chartAt E x
    have hx : x ∈ e.source := mem_chart_source E x
    have hmem : e x ∈ e.target ∩ e.symm ⁻¹' W :=
      ⟨e.map_source hx,show e.symm (e x) ∈ W by rwa [e.left_inv hx]⟩
    obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp (e.symm.isOpen_inter_preimage ow) _ hmem
    let g := f ∘ e.symm
    have sg (z) (hz : z ∈ Metric.ball (e x) r) : ContDiffAt ℝ ∞ g z := by
      have hc := (contMDiffOn_chart_symm («I» := 𝓘(ℝ, E)) (n := ∞) (x := x)).contMDiffAt
        (e.open_target.mem_nhds (sub hz).1)
      exact contMDiffAt_iff_contDiffAt.mp (((hf _ (sub hz).2).1).comp z hc)
    refine ⟨_,fderiv ℝ g,Metric.isOpen_ball,convex_ball _ _,Metric.mem_ball_self hr,
      fun z hz => (sub hz).1,fun z hz => ((sg z hz).fderiv_right (by simp)).contDiffWithinAt,
      fun z hz => (sg z hz).isSymmSndFDerivAt (by
        simp; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)),?_⟩
    intro y hy hv v
    have hm : y ∈ W := by
      have h' : e.symm (e y) ∈ W := (sub hv).2
      rwa [e.left_inv hy] at h'
    have heq : f =ᶠ[𝓝 y] g ∘ e := by
      filter_upwards [e.open_source.mem_nhds hy] with z hz
      exact congrArg f (e.left_inv hz).symm
    have hd : differential E f y = differential E (g ∘ e) y := heq.mfderiv_eq
    rw [← (hf y hm).2,hd]
    exact chart_chain E x y hy (sg _ hv) v

end LeeDeRham.Manifold
end

noncomputable section
open Filter Set Topology
open scoped unitInterval ContDiff Manifold
namespace LeeDeRham.Manifold
variable {M : Type*} [TopologicalSpace M]
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]

variable {E} {a b : Form E M} {L K : Cochain M}

theorem Represents.locally (h : Represents E a L) : LocallyExact E a := by
  intro x
  obtain ⟨V,o,m,f,hf,_⟩ := h x
  exact ⟨V,o,m,f,hf⟩

theorem Represents.add (h : Represents E a L) (k : Represents E b K) :
    Represents E (a+b) (L+K) := by
  intro x
  obtain ⟨V,o,m,f,hf,rf⟩ := h x
  obtain ⟨W,u,n,g,hg,rg⟩ := k x
  refine ⟨V ∩ W,o.inter u,⟨m,n⟩,f+g,?_,?_⟩
  · intro y hy
    obtain ⟨sf,df⟩ := hf y hy.1
    obtain ⟨sg,dg⟩ := hg y hy.2
    refine ⟨sf.add sg,?_⟩
    rw [Pi.add_apply, ← df, ← dg]
    exact mfderiv_add (sf.mdifferentiableAt (by simp)) (sg.mdifferentiableAt (by simp))
  · intro p hp
    rw [LinearMap.add_apply,rf p (fun t => (hp t).1),rg p (fun t => (hp t).2),
      Pi.add_apply,Pi.add_apply]
    abel

theorem Represents.scale (h : Represents E a L) (r : ℝ) :
    Represents E (r • a) (r • L) := by
  intro x
  obtain ⟨V,o,m,f,hf,rf⟩ := h x
  refine ⟨V,o,m,r • f,?_,?_⟩
  · intro y hy
    obtain ⟨sf,df⟩ := hf y hy
    refine ⟨contMDiffAt_const.mul sf,?_⟩
    rw [Pi.smul_apply, ← df]
    exact ((sf.mdifferentiableAt (by simp)).hasMFDerivAt.const_smul r).mfderiv
  · intro p hp
    rw [LinearMap.smul_apply,rf p hp,smul_sub,Pi.smul_apply,Pi.smul_apply]

theorem global_rep {f : M → ℝ} (h : ∀ x, Smooth E f x) :
    Represents E (differential E f) (cob f) :=
  fun x => ⟨univ,isOpen_univ,mem_univ x,f,fun y _ => ⟨h y,rfl⟩,fun p _ => cob_eval f p⟩

variable [IsManifold 𝓘(ℝ, E) ∞ M]

theorem represents_exists (h : LocallyExact E a) : ∃ L, Represents E a L := by
  choose V op mem f hf using h
  let A : Potentials M :=
    ⟨V,op,mem,f,fun i j => increments E (op i) (op j) (hf i) (hf j)⟩
  exact ⟨A.integral,fun x => ⟨V x,op x,mem x,f x,hf x,A.integral_eval x⟩⟩

theorem Represents.unique (h : Represents E a L) (k : Represents E a K) : L = K := by
  apply local_ext
  intro x
  obtain ⟨V,o,m,f,hf,rf⟩ := h x
  obtain ⟨W,u,n,g,hg,rg⟩ := k x
  refine ⟨V ∩ W,o.inter u,⟨m,n⟩,fun p hp => ?_⟩
  rw [rf p (fun t => (hp t).1),rg p (fun t => (hp t).2)]
  exact increments E o u hf hg p 0 1 zero_le_one (fun t _ => (hp t).1) (fun t _ => (hp t).2)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem match_deriv {f g : M → ℝ} {x : M} (hf : Smooth E f x)
    (he : ∀ᶠ y in 𝓝 x, f y - g y = f x - g x) :
    Smooth E g x ∧ differential E g x = differential E f x := by
  let c : M → ℝ := fun _ => f x - g x
  have hh : g =ᶠ[𝓝 x] f - c := by
    filter_upwards [he] with y hy
    change g y = f y - (f x - g x)
    linarith
  have hc : Smooth E c x := contMDiffAt_const
  refine ⟨(hf.sub hc).congr_of_eventuallyEq hh,?_⟩
  have hd : differential E g x = differential E (f-c) x := hh.mfderiv_eq
  have hd' : differential E (f-c) x = differential E f x - differential E c x :=
    mfderiv_sub (hf.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
  have hz : differential E c x = 0 := mfderiv_const
  rw [hd,hd',hz,sub_zero]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem regular_form (h : Regular E L) : ∃ a, Represents E a L := by
  let := ChartedSpace.locallyPathConnectedSpace E M
  choose V op mem f r s using h
  let a : Form E M := fun x => differential E (f x) x
  refine ⟨a,fun x => ⟨V x,op x,mem x,f x,?_,r x⟩⟩
  intro y hy
  exact ⟨s x y hy,(match_deriv (s x y hy)
    ((r x).agree (r y) ((op x).mem_nhds hy) ((op y).mem_nhds (mem y)))).2.symm⟩

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem Represents.exact_of_zero (h : Represents E a L) (hz : restrict M L = 0) :
    ∃ f : M → ℝ, (∀ x, Smooth E f x) ∧ differential E f = a := by
  let := ChartedSpace.locallyPathConnectedSpace E M
  obtain ⟨g,rfl⟩ := cob_of_zero hz
  have rg : Reads (cob g) univ g := fun p _ => cob_eval g p
  have aux (x) : Smooth E g x ∧ differential E g x = a x := by
    obtain ⟨V,o,m,f,hf,rf⟩ := h x
    obtain ⟨sf,df⟩ := hf x m
    rw [← df]
    exact match_deriv sf (rf.agree rg (o.mem_nhds m) univ_mem)
  exact ⟨g,fun x => (aux x).1,funext fun x => (aux x).2⟩
end LeeDeRham.Manifold
end

noncomputable section
open Filter Set Topology
open scoped unitInterval ContDiff Manifold
namespace LeeDeRham.Manifold
variable {M : Type*} [TopologicalSpace M]
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Closed cotangent fields in the locally exact presentation. -/
def closedForms (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] : Submodule ℝ (Form E M) where
  carrier := {a | LocallyExact E a}
  zero_mem' := fun x => ⟨univ,isOpen_univ,mem_univ x,fun _ => 0,
    fun _ _ => ⟨contMDiffAt_const,mfderiv_const⟩⟩
  add_mem' {a b} ha hb := by
    obtain ⟨L,hL⟩ := represents_exists (show LocallyExact E a from ha)
    obtain ⟨K,hK⟩ := represents_exists (show LocallyExact E b from hb)
    exact (hL.add hK).locally
  smul_mem' r a ha := by
    obtain ⟨L,hL⟩ := represents_exists (show LocallyExact E a from ha)
    exact (hL.scale r).locally

/-- Global smooth primitives, defined independently of the period map. -/
def exactForms (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] : Submodule ℝ (closedForms E M) where
  carrier := {a | ∃ f : M → ℝ, (∀ x, Smooth E f x) ∧ differential E f = a.val}
  zero_mem' := ⟨fun _ => 0,fun _ => contMDiffAt_const,funext fun _ => mfderiv_const⟩
  add_mem' := by
    rintro a b ⟨f,sf,df⟩ ⟨g,sg,dg⟩
    refine ⟨f+g,fun x => (sf x).add (sg x),?_⟩
    change differential E (f+g) = a.val + b.val
    rw [← df,← dg]
    exact funext fun x => mfderiv_add ((sf x).mdifferentiableAt (by simp))
      ((sg x).mdifferentiableAt (by simp))
  smul_mem' := by
    rintro r a ⟨f,sf,df⟩
    refine ⟨r • f,fun x => contMDiffAt_const.mul (sf x),?_⟩
    change differential E (r • f) = r • a.val
    rw [← df]
    exact funext fun x => (((sf x).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul r).mfderiv

abbrev FormQuotient {W : Type*} [AddCommGroup W] [Module ℝ W] (B : Submodule ℝ W) :=
  W ⧸ B

abbrev DeRhamH1 (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] :=
  FormQuotient (W := ↥(closedForms E M)) (exactForms E M)

def integrate (a : closedForms E M) : Cochain M :=
  (represents_exists (show LocallyExact E a.val from a.property)).choose

theorem integrate_spec (a : closedForms E M) : Represents E a.val (integrate E a) :=
  (represents_exists (show LocallyExact E a.val from a.property)).choose_spec

def periods (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] : closedForms E M →ₗ[ℝ] (HOne M →ₗ[ℝ] ℝ) where
  toFun a := restrict M (integrate E a)
  map_add' a b := by
    rw [(integrate_spec E (a+b)).unique ((integrate_spec E a).add (integrate_spec E b)),map_add]
  map_smul' r a := by
    rw [(integrate_spec E (r • a)).unique ((integrate_spec E a).scale r),map_smul]
    rfl

theorem exact_eq_ker : exactForms E M = LinearMap.ker (periods E M) := by
  ext a
  constructor
  · rintro ⟨f,sf,df⟩
    have hr : Represents E a.val (cob f) := df ▸ global_rep sf
    change restrict M (integrate E a) = 0
    rw [(integrate_spec E a).unique hr,cob_zero]
  · exact (integrate_spec E a).exact_of_zero

theorem mem_closedForms (a : Form E M) :
    a ∈ closedForms E M ↔ ChartClosed E a := (chartClosed_iff E a).symm

def comparisonOfSurjective {W Y : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Y] [Module ℝ Y] (B : Submodule ℝ W) (p : W →ₗ[ℝ] Y)
    (h : B = LinearMap.ker p) (hs : Function.Surjective p) : Comparison B p where
  equiv := (Submodule.quotEquivOfEq _ _ h).trans (p.quotKerEquivOfSurjective hs)
  onClass a := by
    rw [LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
  sameClass _ _ := Submodule.Quotient.eq B

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

theorem periods_surjective : Function.Surjective (periods E M) := by
  intro L
  obtain ⟨K,hK⟩ := L.exists_extend
  obtain ⟨g,hg⟩ := smooth_representative E K
  obtain ⟨a,ha⟩ := regular_form hg
  let b : closedForms E M := ⟨a,ha.locally⟩
  refine ⟨b,?_⟩
  change restrict M (integrate E b) = L
  rw [(integrate_spec E b).unique ha,map_sub,cob_zero,sub_zero]
  exact hK

/-- The comparison includes onClass and sameClass for representatives. -/
def result : Comparison (W := ↥(closedForms E M)) (Y := HOne M →ₗ[ℝ] ℝ)
    (exactForms E M) (periods E M) :=
  comparisonOfSurjective (W := ↥(closedForms E M)) (Y := HOne M →ₗ[ℝ] ℝ)
    (exactForms E M) (periods E M) (exact_eq_ker E) (periods_surjective E)

/-- Degree-one de Rham comparison for Hausdorff sigma-compact smooth manifolds
modelled on a finite-dimensional real normed space. -/
def deRhamOne : DeRhamH1 E M ≃ₗ[ℝ] (HOne M →ₗ[ℝ] ℝ) :=
  (result E (M := M)).equiv

end LeeDeRham.Manifold
end


open scoped ContDiff Manifold
open LeeDeRham.Manifold
theorem solution (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] :
    ∃ (Z : Submodule ℝ (Form E M)) (B : Submodule ℝ Z)
      (P : Z →ₗ[ℝ] (HOne M →ₗ[ℝ] ℝ)),
      (∀ a, a ∈ Z ↔ ChartClosed E a) ∧
      (∀ a : Z, a ∈ B ↔ ∃ f : M → ℝ, (∀ x, Smooth E f x) ∧ differential E f = a.val) ∧
      (∀ a : Z, ∃ L : Cochain M, Represents E a.val L ∧ restrict M L = P a) ∧
      Nonempty (Comparison (W := ↥Z) (Y := HOne M →ₗ[ℝ] ℝ) B P) := by
  refine ⟨closedForms E M, exactForms E M, periods E M, mem_closedForms E,
    fun _ => Iff.rfl, ?_, ⟨result E⟩⟩
  exact fun a => ⟨integrate E a, integrate_spec E a, rfl⟩
