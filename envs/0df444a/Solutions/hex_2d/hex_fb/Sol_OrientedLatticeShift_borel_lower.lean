-- Prove2me | solution 1 for OrientedLatticeShift.borel_lower
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-17T05:25:52.839254+00:00
-- url     : https://prove2.me/submissions/83a6b153-5bbc-4a1f-b139-cfc46383aa7b

import Definitions.hex_3e.hex_e7.Def_OrientedLatticeShift
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Instances.Int
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Abel

set_option autoImplicit false

open Set Filter

namespace OrientedLatticeShift

namespace Diagonal

variable {d k : ℕ}

theorem shift_add (g h : Lattice d) (x : Config d) :
    shift g (shift h x) = shift (g + h) x := by
  funext t
  simp only [shift, add_assoc]

theorem continuous_shift (g : Lattice d) : Continuous (shift g) :=
  continuous_pi fun t => continuous_apply (t + g)

def shiftHomeo (g : Lattice d) : Config d ≃ₜ Config d where
  toFun := shift g
  invFun := shift (-g)
  left_inv x := by rw [shift_add, neg_add_cancel]; funext t; simp [shift]
  right_inv x := by rw [shift_add, add_neg_cancel]; funext t; simp [shift]
  continuous_toFun := continuous_shift g
  continuous_invFun := continuous_shift (-g)

/-- Along a vector whose i-th coordinate is one, the positive orbit of a generic
array visits any prescribed nonempty open set. -/
theorem generic_visit (v : Lattice d) (i : Fin d) (hv : v i = 1)
    {U : Set (Config d)} (ho : IsOpen U) (hu : U.Nonempty) :
    ∀ᶠ x in residual (Config d), ∃ n : ℕ, shift (n • v) x ∈ U := by
  classical
  change {x | ∃ n : ℕ, shift (n • v) x ∈ U} ∈ residual _
  apply residual_of_dense_open
  · simp only [Set.ofPred_exists]
    exact isOpen_iUnion fun n => ho.preimage (continuous_shift (n • v))
  rw [dense_iff_inter_open]
  rintro W hw ⟨x,hx⟩
  obtain ⟨y,hy⟩ := hu
  obtain ⟨I,A,hA,hi⟩ := isOpen_pi_iff.mp hw x hx
  obtain ⟨J,B,hB,hj⟩ := isOpen_pi_iff.mp ho y hy
  obtain ⟨p,hp⟩ := (I.finite_toSet.image (fun t => t i)).bddAbove
  obtain ⟨q,hq⟩ := (J.finite_toSet.image (fun t => t i)).bddBelow
  let n := (p - q).toNat + 1
  have hn : ∀ t ∈ J, t + n • v ∉ I := by
    intro t ht ht'
    have he : (t + n • v) i ≤ p := hp ⟨_, ht', rfl⟩
    have le : q ≤ t i := hq ⟨_, ht, rfl⟩
    rw [Pi.add_apply, Pi.smul_apply, hv, nsmul_eq_mul, mul_one] at he
    unfold n at he
    omega
  let z : Config d := fun t => if t ∈ I then x t else y (t - n • v)
  refine ⟨z, hi ?_, n, hj ?_⟩
  · intro t ht
    have h : t ∈ I := ht
    simpa [z, h] using (hA t h).2
  · intro t ht
    have h : t ∈ J := ht
    simpa only [shift, z, if_neg (hn t h), add_sub_cancel_right] using (hB t h).2

theorem generic_free (v : Lattice d) (i : Fin d) (hv : v i = 1) :
    ∀ᶠ x in residual (Config d), Free x := by
  unfold Free
  apply eventually_countable_forall.mpr
  intro g
  by_cases hg : g = 0
  · exact Eventually.of_forall fun _ _ => hg
  have ho : IsOpen {x : Config d | x g ≠ x 0} :=
    isOpen_ne_fun (continuous_apply _) (continuous_apply _)
  have hne : {x : Config d | x g ≠ x 0}.Nonempty := by
    refine ⟨fun t => if t = 0 then 1 else 0, ?_⟩
    simp [hg]
  filter_upwards [generic_visit v i hv ho hne] with x h
  rintro hper
  obtain ⟨n,hn⟩ := h
  have he := congrFun hper (n • v)
  exfalso
  apply hn
  simpa only [shift, zero_add, add_comm g] using he

theorem lift_open {c : FreePart d → Fin k}
    (hc : @Measurable _ _ (borel _) (borel _) c) (a : Fin k) :
    ∃ U : Set (Config d), IsOpen U ∧
      ∀ᶠ x in residual (Config d), ∀ hx : Free x, c ⟨x,hx⟩ = a ↔ x ∈ U := by
  borelize (Config d)
  have hm : @MeasurableSet (FreePart d) (borel _) (c ⁻¹' {a}) :=
    hc (by borelize (Fin k); exact isClosed_singleton.measurableSet)
  rw [borel_comap (f := fun x : FreePart d => x.val)] at hm
  obtain ⟨s,hs,he⟩ := hm
  obtain ⟨U,hu,hU⟩ := MeasurableSet.residualEq_isOpen hs
  refine ⟨U,hu,?_⟩
  filter_upwards [hU.mem_iff] with x hx
  intro h
  change (⟨x,h⟩ : FreePart d) ∈ c ⁻¹' {a} ↔ x ∈ U
  rw [← he]
  exact hx

/-- All translates of one generic configuration see every color used on that
orbit along their positive diagonal rays. -/
theorem generic_orbit (v : Lattice d) (i : Fin d) (hv : v i = 1)
    {c : FreePart d → Fin k} (hc : @Measurable _ _ (borel _) (borel _) c) :
    ∃ x : FreePart d, ∀ g h : Lattice d, ∃ n : ℕ,
      c (translate (n • v + g) x) = c (translate h x) := by
  classical
  choose U ho hu using lift_open hc
  have good : ∀ᶠ x in residual (Config d),
      ∀ g : Lattice d, ∀ a : Fin k, ∀ h : Free (shift g x),
        c ⟨shift g x,h⟩ = a ↔ shift g x ∈ U a := by
    apply eventually_countable_forall.mpr
    intro g
    apply eventually_countable_forall.mpr
    intro a
    exact (tendsto_residual_of_isOpenMap (shiftHomeo g).continuous
      (shiftHomeo g).isOpenMap).eventually (hu a)
  have hits : ∀ᶠ x in residual (Config d),
      ∀ g : Lattice d, ∀ a : Fin k, (U a).Nonempty →
        ∃ n : ℕ, shift (n • v + g) x ∈ U a := by
    apply eventually_countable_forall.mpr
    intro g
    apply eventually_countable_forall.mpr
    intro a
    by_cases h : (U a).Nonempty
    · have ht := (tendsto_residual_of_isOpenMap (shiftHomeo g).continuous
         (shiftHomeo g).isOpenMap).eventually (generic_visit v i hv (ho a) h)
      filter_upwards [ht] with x hx
      obtain ⟨n,hn⟩ := hx
      exact fun _ => ⟨n, by rw [← shift_add]; exact hn⟩
    · exact Eventually.of_forall fun _ hh => False.elim (h hh)
  obtain ⟨x,hfree,hg,hh⟩ := (dense_of_mem_residual
    ((generic_free v i hv).and (good.and hits))).nonempty
  let y : FreePart d := ⟨x,hfree⟩
  refine ⟨y,?_⟩
  intro g h
  let a := c (translate h y)
  have ha : shift h x ∈ U a := (hg h a (translate h y).property).mp rfl
  obtain ⟨n,hn⟩ := hh g a ⟨_,ha⟩
  exact ⟨n, (hg _ a (translate (n • v + g) y).property).mpr hn⟩

/-- A finite oriented graph in which every vertex is a successor of a
branching vertex, and which has no sinks, needs at least five vertices. -/
theorem branching_bound {R : Fin k → Fin k → Prop} (hR : Oriented R)
    (S : Set (Fin k)) (ne : S.Nonempty)
    (out : ∀ a ∈ S, ∃ t ∈ S, R a t)
    (pred : ∀ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, R b a ∧ R b c ∧ a ≠ c) :
    5 ≤ k := by
  by_contra! small
  obtain ⟨irr,asymm⟩ := hR
  obtain ⟨u,hu⟩ := ne
  obtain ⟨a,ha,w,hw,hau,haw,huw⟩ := pred u hu
  obtain ⟨b,hb,x,hx,hba,hbx,hax⟩ := pred a ha
  obtain ⟨c,_,y,_,hcb,hcy,hby⟩ := pred b hb
  have diff : ∀ {s t}, R s t → s ≠ t := by
    rintro s _ h rfl
    exact irr s h
  have hab : a ≠ b := (diff hba).symm
  have hbc : b ≠ c := (diff hcb).symm
  have hbx' : b ≠ x := diff hbx
  have hac : a ≠ c := fun e => asymm b a hba (e.symm ▸ hcb)
  have hcx : c ≠ x := fun e => asymm c b hcb (e.symm ▸ hbx)
  have cover (z : Fin k) : z = a ∨ z = b ∨ z = c ∨ z = x := by
    by_contra! hn
    obtain ⟨h1,h2,h3,h4⟩ := hn
    have hc := Finset.card_le_univ ({z,a,b,c,x} : Finset (Fin k))
    have card5 : ({z,a,b,c,x} : Finset (Fin k)).card = 5 := by
      simp [Finset.card_insert_of_notMem, hab,hac,hax,hbc,hbx',hcx,h1,h2,h3,h4]
    rw [card5,Fintype.card_fin] at hc
    exact (Nat.not_le.mpr small) hc
  have hca : R a c ∧ R a x := by
    have h1 := cover u
    have h2 := cover w
    have h3 := asymm b a hba
    have h4 := irr a
    grind only
  have hxc : R c x := by
    have h1 := cover y
    have h2 := asymm a c hca.1
    have h3 := irr c
    grind only
  obtain ⟨z,_,hz⟩ := out x hx
  rcases cover z with rfl|rfl|rfl|rfl
  · exact asymm _ _ hz hca.2
  · exact asymm _ _ hz hbx
  · exact asymm _ _ hz hxc
  · exact irr _ hz

theorem apply_shift (x : FreePart d) (g h : Lattice d) :
    translate g (translate h x) = translate (g + h) x :=
  Subtype.ext (shift_add g h x.val)

/-- One can move from either color occurrence to a different color along a
diagonal. The first change exhibits two successors of a common predecessor. -/
theorem lower (d : ℕ) (hd : 1 < d) (k : ℕ) (hc : HasBorel d k) : 5 ≤ k := by
  classical
  obtain ⟨R,hR,c,hc,he⟩ := hc
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, hd⟩
  let v := basis i - basis j
  have hne : i ≠ j := by simp [i,j]
  have hv : v i = 1 := by simp [v, basis, hne]
  obtain ⟨x,hx⟩ := generic_orbit v i hv hc
  let f (g : Lattice d) := c (translate g x)
  have step (b : Fin d) (g : Lattice d) : R (f g) (f (basis b + g)) :=
    he _ _ ⟨b, (apply_shift x (basis b) g).symm⟩
  apply branching_bound hR (Set.range f) (Set.range_nonempty f)
  · rintro _ ⟨g,rfl⟩
    exact ⟨_,⟨_,rfl⟩,step i g⟩
  rintro _ ⟨g,rfl⟩
  have changeSome : ∃ n : ℕ, f (n • v + g) = f g ∧ f ((n+1) • v + g) ≠ f g := by
    by_contra! h
    have const (n : ℕ) : f (n • v + g) = f g := by
      induction n with
      | zero => simp
      | succ n ih => exact h n ih
    obtain ⟨n,hn⟩ := hx g (basis i + g)
    have same : f (basis i + g) = f g := Eq.trans hn.symm (const n)
    exact hR.1 _ (same ▸ step i g)
  obtain ⟨n,ha,hb⟩ := changeSome
  let t := n • v + g - basis j
  refine ⟨f t,⟨t,rfl⟩,_,⟨(n+1) • v + g,rfl⟩,?_,?_,hb.symm⟩
  · have h := step j t
    rw [show basis j + t = n • v + g from add_sub_cancel _ _,ha] at h
    exact h
  · have h := step i t
    rw [show basis i + t = (n+1) • v + g by
      rw [succ_nsmul]
      unfold t v
      abel] at h
    exact h

end Diagonal

end OrientedLatticeShift

open OrientedLatticeShift

theorem solution (d : ℕ) (hd : 1 < d) (k : ℕ) (hc : HasBorel d k) : 5 ≤ k :=
  Diagonal.lower d hd k hc
